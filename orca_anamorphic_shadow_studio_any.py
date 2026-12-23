# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy", "rectpack", "manifold3d", "contourpy", "shapely"]
# [tool.orcaslicer.plugin]
# name = "Orca Anamorphic Shadow Studio"
# description = "100% offline Anamorphic Shadow Projection Box & Wall-Mounted Shadow Frame generator for OrcaSlicer 2.5+: exact ray-casted 4-wall shadow frames for TCG cards/photos, tabletop portrait/stencil projector boxes with Auto-Bridges or 2-color AMS Clear+Black slides, live Wall Shadow Simulator + 3D orbit viewport, Flat-Pack rectpack nesting, and 0 open edges."
# author = "sevenlabs3d"
# version = "1.1.0"
# ///
"""
Orca Anamorphic Shadow Studio — v1.1.0 (by sevenlabs3d)

100% Offline Optical Ray-Casting Shadow Box & Wall-Mounted Shadow Frame Engine
for OrcaSlicer 2.5+. Supports Wall-Mounted Shadow Frames (TCG card / photo /
emblem with 4 ray-casted shadow walls) and Tabletop Anamorphic Projector Boxes
(1-Color Stencil + Auto-Bridges OR 2-Color AMS Clear + Black Portrait Slides),
with live Wall Shadow Simulator + 3D Orbit Viewport. Strictly Low-Risk.
"""
import base64
import copy as _copy  # noqa: F401
import encodings.cp437 as _cp437  # noqa: F401
import xml.etree.ElementTree as _ET  # noqa: F401
import io
import json
import math
import struct
import time
import zipfile
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:
    import orca
except ImportError:
    orca = None

import numpy as np

try:
    from rectpack import newPacker as _new_packer
except ImportError:
    _new_packer = None

try:
    import manifold3d as _m3d
except ImportError:
    _m3d = None

try:
    import contourpy as _contourpy
except ImportError:
    _contourpy = None

try:
    from shapely.geometry import LineString as _ShapelyLine
    from shapely.geometry import Polygon as _ShapelyPoly
    from shapely.ops import nearest_points as _nearest_points
    from shapely.ops import unary_union as _unary_union
except ImportError:
    _ShapelyLine = None
    _ShapelyPoly = None
    _nearest_points = None
    _unary_union = None

PLUGIN_VERSION = "1.1.0"
PLUGIN_NAME = "Orca Anamorphic Shadow Studio"
PLUGIN_AUTHOR = "sevenlabs3d"

Pt2 = Tuple[float, float]
MeshPart = Tuple[str, str, Any, Any]  # (name, hex_color, verts_np, tris_np)

MATERIAL_DENSITY = {"PLA": 1.24, "PETG": 1.27, "ABS": 1.04}


# =============================================================================
# 1. Pure-NumPy Watertight Primitive MeshBuilder (0 Open Edges Guaranteed)
# =============================================================================
class MeshBuilder:
    """Strictly watertight mesh builder where every primitive emits independent closed manifold shells."""

    def __init__(self) -> None:
        self.verts: List[Tuple[float, float, float]] = []
        self.tris: List[Tuple[int, int, int]] = []

    def add_box(self, x0: float, y0: float, z0: float, x1: float, y1: float, z1: float) -> None:
        if x1 <= x0 + 1e-5 or y1 <= y0 + 1e-5 or z1 <= z0 + 1e-5:
            return
        b = len(self.verts)
        self.verts.extend([
            (float(x0), float(y0), float(z0)), (float(x1), float(y0), float(z0)),
            (float(x1), float(y1), float(z0)), (float(x0), float(y1), float(z0)),
            (float(x0), float(y0), float(z1)), (float(x1), float(y0), float(z1)),
            (float(x1), float(y1), float(z1)), (float(x0), float(y1), float(z1)),
        ])
        self.tris.extend([
            (b + 0, b + 2, b + 1), (b + 0, b + 3, b + 2),
            (b + 4, b + 5, b + 6), (b + 4, b + 6, b + 7),
            (b + 0, b + 1, b + 5), (b + 0, b + 5, b + 4),
            (b + 2, b + 3, b + 7), (b + 2, b + 7, b + 6),
            (b + 1, b + 2, b + 6), (b + 1, b + 6, b + 5),
            (b + 3, b + 0, b + 4), (b + 3, b + 4, b + 7),
        ])

    def add_ring_prism(self, outer: Sequence[Pt2], inner: Sequence[Pt2], z0: float, z1: float) -> None:
        n = len(outer)
        if n < 3 or len(inner) != n or z1 <= z0 + 1e-5:
            return
        bo = len(self.verts)
        for x, y in outer:
            self.verts.append((float(x), float(y), float(z0)))
        to = len(self.verts)
        for x, y in outer:
            self.verts.append((float(x), float(y), float(z1)))
        bi = len(self.verts)
        for x, y in inner:
            self.verts.append((float(x), float(y), float(z0)))
        ti = len(self.verts)
        for x, y in inner:
            self.verts.append((float(x), float(y), float(z1)))
        for i in range(n):
            j = (i + 1) % n
            self.tris.append((bo + i, bo + j, to + j))
            self.tris.append((bo + i, to + j, to + i))
            self.tris.append((bi + j, bi + i, ti + i))
            self.tris.append((bi + j, ti + i, ti + j))
            self.tris.append((to + i, to + j, ti + j))
            self.tris.append((to + i, ti + j, ti + i))
            self.tris.append((bo + j, bo + i, bi + i))
            self.tris.append((bo + j, bi + i, bi + j))

    def add_numpy(self, v: Any, t: Any) -> None:
        va = np.asarray(v, dtype=np.float32)
        ta = np.asarray(t, dtype=np.int32)
        if len(va) == 0 or len(ta) == 0:
            return
        off = len(self.verts)
        for row in va:
            self.verts.append((float(row[0]), float(row[1]), float(row[2])))
        for row in ta:
            self.tris.append((int(row[0]) + off, int(row[1]) + off, int(row[2]) + off))

    def to_numpy(self) -> Tuple[Any, Any]:
        if not self.verts:
            return np.zeros((0, 3), dtype=np.float32), np.zeros((0, 3), dtype=np.int32)
        return np.asarray(self.verts, dtype=np.float32), np.asarray(self.tris, dtype=np.int32)

    @staticmethod
    def count_open_edges(tris: Any) -> int:
        if len(tris) == 0:
            return 0
        e = np.concatenate([tris[:, [0, 1]], tris[:, [1, 2]], tris[:, [2, 0]]], axis=0)
        e = np.sort(e, axis=1)
        _, cnts = np.unique(e, axis=0, return_counts=True)
        return int(np.sum(cnts == 1))

    @staticmethod
    def estimate_volume_cm3(v: Any, t: Any) -> float:
        if len(v) == 0 or len(t) == 0:
            return 0.0
        v0 = v[t[:, 0]].astype(np.float64)
        v1 = v[t[:, 1]].astype(np.float64)
        v2 = v[t[:, 2]].astype(np.float64)
        signed = np.sum(np.einsum("ij,ij->i", v0, np.cross(v1, v2))) / 6.0
        return float(abs(signed) / 1000.0)


def circle_ring(cx: float, cy: float, r: float, segs: int = 32) -> List[Pt2]:
    return [(cx + r * math.cos(2.0 * math.pi * i / segs), cy + r * math.sin(2.0 * math.pi * i / segs)) for i in range(segs)]


def _signed_area_2d(pts: Sequence[Pt2]) -> float:
    a = 0.0
    n = len(pts)
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        a += x0 * y1 - x1 * y0
    return 0.5 * a


# =============================================================================
# 2. Optical Ray-Casting + Contour/Bridge Engine (0 Open Edges Guaranteed)
# =============================================================================
def _decode_mask(mask_obj: Optional[Dict[str, Any]]) -> Any:
    """Decode binary silhouette mask sent from browser canvas (1 = DARK/SHADOW, 0 = LIGHT/OPEN)."""
    if isinstance(mask_obj, dict) and mask_obj.get("b64") and mask_obj.get("w") and mask_obj.get("h"):
        try:
            w = int(mask_obj["w"])
            h = int(mask_obj["h"])
            raw = base64.b64decode(mask_obj["b64"])
            if 8 <= w <= 512 and 8 <= h <= 512 and len(raw) == w * h:
                arr = np.frombuffer(raw, dtype=np.uint8).reshape((h, w))
                return (arr >= 128).astype(np.uint8)
        except Exception:
            pass
    # Procedural fallback dragon/wing silhouette for headless CLI self-tests
    H, W = 128, 128
    yy, xx = np.mgrid[0:H, 0:W]
    nx = (xx - W * 0.5) / (W * 0.5)
    ny = (H * 0.5 - yy) / (H * 0.5)
    body = (nx * nx / 0.14 + ny * ny / 0.35) <= 1.0
    wings = (np.abs(nx) > 0.18) & (np.abs(nx) < 0.92) & (ny > -0.25 + 0.35 * np.abs(nx)) & (ny < 0.72 - 0.18 * (np.abs(nx) - 0.55) ** 2)
    head = ((nx + 0.04) ** 2 / 0.04 + (ny - 0.62) ** 2 / 0.03) <= 1.0
    tail = (ny < -0.25) & (ny > -0.82) & (np.abs(nx - 0.35 * (-ny - 0.25)) < 0.12)
    return (body | wings | head | tail).astype(np.uint8)


def _bridge_floating_islands_grid(grid: Any, sx: float, sy: float, bridge_w_mm: float = 1.6) -> Tuple[Any, int]:
    """Connect any floating solid islands in a 2D binary grid to the main component using shortest bridges."""
    g = (np.asarray(grid, dtype=np.uint8) > 0).astype(np.uint8).copy()
    gh, gw = g.shape
    if int(g.sum()) == 0:
        return g, 0
    visited = np.zeros((gh, gw), dtype=np.uint8)
    comps: List[List[Tuple[int, int]]] = []
    for r in range(gh):
        for c in range(gw):
            if g[r, c] and not visited[r, c]:
                stack = [(r, c)]
                visited[r, c] = 1
                comp: List[Tuple[int, int]] = []
                while stack:
                    cr, cc = stack.pop()
                    comp.append((cr, cc))
                    if cr > 0 and g[cr - 1, cc] and not visited[cr - 1, cc]:
                        visited[cr - 1, cc] = 1; stack.append((cr - 1, cc))
                    if cr + 1 < gh and g[cr + 1, cc] and not visited[cr + 1, cc]:
                        visited[cr + 1, cc] = 1; stack.append((cr + 1, cc))
                    if cc > 0 and g[cr, cc - 1] and not visited[cr, cc - 1]:
                        visited[cr, cc - 1] = 1; stack.append((cr, cc - 1))
                    if cc + 1 < gw and g[cr, cc + 1] and not visited[cr, cc + 1]:
                        visited[cr, cc + 1] = 1; stack.append((cr, cc + 1))
                comps.append(comp)
    if len(comps) <= 1:
        return g, 0
    # Anchor component: prefer component touching border/bottom, else largest
    def _comp_key(comp: List[Tuple[int, int]]) -> Tuple[int, int]:
        touches_edge = 1 if any(r == 0 or r == gh - 1 or c == 0 or c == gw - 1 for r, c in comp) else 0
        return (touches_edge, len(comp))
    comps.sort(key=_comp_key, reverse=True)
    main_pts = np.asarray(comps[0], dtype=np.float32)
    rad_r = max(1, int(round((bridge_w_mm * 0.5) / max(0.1, sy))))
    rad_c = max(1, int(round((bridge_w_mm * 0.5) / max(0.1, sx))))
    bridges = 0
    for comp in comps[1:]:
        if len(comp) < 2:
            continue
        isl_pts = np.asarray(comp, dtype=np.float32)
        # Subsample large sets for fast nearest-pixel search
        m_sub = main_pts[::max(1, len(main_pts) // 320)]
        i_sub = isl_pts[::max(1, len(isl_pts) // 160)]
        dr = (m_sub[:, 0:1] - i_sub[None, :, 0]) * sy
        dc = (m_sub[:, 1:2] - i_sub[None, :, 1]) * sx
        dist2 = dr * dr + dc * dc
        idx = int(np.argmin(dist2))
        mi, ii = divmod(idx, len(i_sub))
        r0, c0 = float(m_sub[mi, 0]), float(m_sub[mi, 1])
        r1, c1 = float(i_sub[ii, 0]), float(i_sub[ii, 1])
        steps = max(4, int(math.hypot(r1 - r0, c1 - c0) * 2.0) + 1)
        for s in range(steps + 1):
            t = s / float(steps)
            rr = int(round(r0 + (r1 - r0) * t))
            cc = int(round(c0 + (c1 - c0) * t))
            r_lo, r_hi = max(0, rr - rad_r), min(gh, rr + rad_r + 1)
            c_lo, c_hi = max(0, cc - rad_c), min(gw, cc + rad_c + 1)
            g[r_lo:r_hi, c_lo:c_hi] = 1
        main_pts = np.concatenate([main_pts, isl_pts], axis=0)
        bridges += 1
    return g, bridges


def _sample_wall_grid(
    wall_mask: Any,
    wall_w_mm: float,
    wall_h_mm: float,
    solid_mask_u_z: Any,
    z_thick: float,
    auto_bridges: bool = True,
    bridge_w_mm: float = 1.6,
) -> Tuple[Any, Any, int]:
    """Convert a 2D binary panel (row 0 = top/max_y, row H-1 = bottom/0) into a flat watertight 3D panel on Z=[0, z_thick]."""
    grid = (np.asarray(solid_mask_u_z, dtype=np.uint8) > 0).astype(np.uint8)
    gh, gw = grid.shape
    bridges_added = 0
    if int(grid.sum()) == 0:
        return np.zeros((0, 3), dtype=np.float32), np.zeros((0, 3), dtype=np.int32), 0

    sx = wall_w_mm / float(gw)
    sy = wall_h_mm / float(gh)
    # Universal 2D grid Auto-Bridges: guarantees 1 single connected component in BOTH manifold3d and NumPy fallback!
    if auto_bridges:
        grid, bridges_added = _bridge_floating_islands_grid(grid, sx, sy, bridge_w_mm)

    # High-precision path: contourpy + shapely (with MOVETO ring splitting + Y-flip winding fix!) + manifold3d
    if _contourpy is not None and _m3d is not None:
        try:
            pad = np.pad(grid, 1, mode="constant", constant_values=0)
            ph, pw = pad.shape
            cg = _contourpy.contour_generator(z=pad.astype(np.float64), fill_type="OuterCode")
            filled = cg.filled(0.5, 1.5)
            polys_raw = filled[0] if isinstance(filled, tuple) else filled
            codes_raw = filled[1] if (isinstance(filled, tuple) and len(filled) > 1) else [None] * len(polys_raw)
            cs_rings: List[List[Tuple[float, float]]] = []
            for poly_pts, poly_codes in zip(polys_raw, codes_raw):
                if len(poly_pts) < 3:
                    continue
                # Split OuterCode concatenated outer+hole rings at every MOVETO (code == 1)
                if poly_codes is not None and len(poly_codes) == len(poly_pts):
                    starts = [idx for idx, cd in enumerate(poly_codes) if int(cd) == 1]
                    if not starts:
                        starts = [0]
                    sub_rings = [poly_pts[starts[k]:(starts[k + 1] if k + 1 < len(starts) else len(poly_pts))] for k in range(len(starts))]
                else:
                    sub_rings = [poly_pts]
                for ring_pts in sub_rings:
                    if len(ring_pts) < 3:
                        continue
                    pts_mm: List[Tuple[float, float]] = []
                    for px, py in ring_pts:
                        mx = -wall_w_mm * 0.5 + (float(px) - 1.0) * sx
                        # Flip Y (row 0 -> top = wall_h_mm, row gh -> bottom = 0) -> MUST reverse winding!
                        my = max(0.0, (float(ph - 1) - float(py) - 1.0) * sy)
                        pts_mm.append((mx, my))
                    pts_mm.reverse()
                    if abs(_signed_area_2d(pts_mm)) > 1e-4:
                        cs_rings.append(pts_mm)

            if cs_rings and _ShapelyPoly is not None:
                outers = [r for r in cs_rings if _signed_area_2d(r) > 0]
                holes = [r for r in cs_rings if _signed_area_2d(r) < 0]
                built = []
                for o in outers:
                    po = _ShapelyPoly(o).buffer(0)
                    if po.is_empty:
                        continue
                    my_h = []
                    for hl in holes:
                        phl = _ShapelyPoly(hl).buffer(0)
                        if not phl.is_empty and po.contains(phl.representative_point()):
                            my_h.append(hl)
                    pc = _ShapelyPoly(o, my_h).buffer(0)
                    if not pc.is_empty and pc.area > 0.25:
                        built.append(pc)

                if built:
                    merged = _unary_union(built).simplify(max(0.08, min(sx, sy) * 0.35), preserve_topology=True)
                    # Auto-Bridge floating islands to main connected component!
                    if auto_bridges and hasattr(merged, "geoms") and len(list(merged.geoms)) > 1 and _nearest_points is not None:
                        comps = sorted([g for g in merged.geoms if not g.is_empty and g.area > 0.2], key=lambda g: -g.area)
                        main_g = comps[0]
                        bw = max(1.0, min(4.0, float(bridge_w_mm)))
                        for isl in comps[1:]:
                            p1, p2 = _nearest_points(main_g, isl)
                            br = _ShapelyLine([p1, p2]).buffer(bw * 0.5, cap_style=2)
                            main_g = _unary_union([main_g, isl, br])
                            bridges_added += 1
                        merged = main_g

                    geoms = list(merged.geoms) if hasattr(merged, "geoms") else [merged]
                    clean_rings: List[List[Tuple[float, float]]] = []
                    for g in geoms:
                        if g.is_empty or g.area < 0.2:
                            continue
                        ext = list(g.exterior.coords)[:-1]
                        if _signed_area_2d(ext) < 0:
                            ext.reverse()
                        clean_rings.append([(float(x), float(y)) for x, y in ext])
                        for intr in g.interiors:
                            hl = list(intr.coords)[:-1]
                            if _signed_area_2d(hl) > 0:
                                hl.reverse()
                            clean_rings.append([(float(x), float(y)) for x, y in hl])
                    if clean_rings:
                        cs_rings = clean_rings

            if cs_rings:
                _fr_eo = getattr(getattr(_m3d, "FillRule", None), "EvenOdd", None)
                cs = _m3d.CrossSection(cs_rings, _fr_eo) if _fr_eo is not None else _m3d.CrossSection(cs_rings)
                if cs.is_empty():
                    _ccw = [list(reversed(r)) if _signed_area_2d(r) < 0 else r for r in cs_rings]
                    cs = _m3d.CrossSection(_ccw)
                m = _m3d.Manifold.extrude(cs, float(z_thick))
                mesh = m.to_mesh()
                v = np.asarray(mesh.vert_properties[:, :3], dtype=np.float32)
                t = np.asarray(mesh.tri_verts, dtype=np.int32)
                if len(v) > 0 and len(t) > 0:
                    return v, t, bridges_added
        except Exception:
            pass

    # Pure-NumPy watertight run-length fallback (0 open edges guaranteed!)
    mb = MeshBuilder()
    sx = wall_w_mm / float(gw)
    sy = wall_h_mm / float(gh)
    for r in range(gh):
        row = grid[r]
        c = 0
        while c < gw:
            if row[c]:
                c2 = c + 1
                while c2 < gw and row[c2]:
                    c2 += 1
                x0 = -wall_w_mm * 0.5 + c * sx
                x1 = -wall_w_mm * 0.5 + c2 * sx
                y1 = wall_h_mm - r * sy
                y0 = wall_h_mm - (r + 1) * sy
                mb.add_box(x0, y0, 0.0, x1, y1, z_thick)
                c = c2
            else:
                c += 1
    v, t = mb.to_numpy()
    return v, t, bridges_added


def _transform_wall_to_3d(v: Any, side: str, frame_w: float, frame_h: float, wall_t: float) -> Any:
    """Place a flat wall mesh (X in [-L/2, L/2], Y in [0, D], Z in [0, t]) onto one of the 4 sides of the frame."""
    va = np.asarray(v, dtype=np.float32).copy()
    if len(va) == 0:
        return va
    u = va[:, 0].copy()  # along wall length
    d = va[:, 1].copy()  # depth away from wall (0..D)
    th = va[:, 2].copy()  # thickness (0..wall_t)
    hw, hh = frame_w * 0.5, frame_h * 0.5
    out = np.zeros_like(va)
    if side == "top":
        out[:, 0] = u
        out[:, 1] = hh - th
        out[:, 2] = d
    elif side == "bottom":
        out[:, 0] = u
        out[:, 1] = -hh + th
        out[:, 2] = d
    elif side == "right":
        out[:, 0] = hw - th
        out[:, 1] = u
        out[:, 2] = d
    elif side == "left":
        out[:, 0] = -hw + th
        out[:, 1] = u
        out[:, 2] = d
    out[:, 2] = np.maximum(0.0, out[:, 2])
    return out


def _fix_winding_if_mirrored(v: Any, t: Any, side: str) -> Any:
    """Ensure outward-facing triangle winding after axis permutation."""
    ta = np.asarray(t, dtype=np.int32).copy()
    if side in ("bottom", "left") and len(ta) > 0:
        ta = ta[:, [0, 2, 1]]
    return ta


class AnamorphicShadowEngine:

    @staticmethod
    def build_wall_shadow_frame(spec: Dict[str, Any]) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
        """Mode 1: Wall-Mounted Shadow Frame (Charizard / TCG Card / Photo style) with exact 4-wall ray-casting."""
        sil = _decode_mask(spec.get("mask"))
        sh, sw = sil.shape
        frame_w = max(45.0, min(180.0, float(spec.get("frame_w", 72.0))))
        frame_h = max(45.0, min(200.0, float(spec.get("frame_h", 97.0))))
        box_d = max(18.0, min(75.0, float(spec.get("box_depth", 32.0))))
        wall_t = max(1.6, min(4.0, float(spec.get("wall_mm", 2.4))))
        led_z = max(box_d + 2.0, min(120.0, float(spec.get("led_z", box_d + 8.0))))
        shadow_w = max(frame_w * 2.2, min(1200.0, float(spec.get("shadow_w", 460.0))))
        shadow_h = max(frame_h * 2.2, min(1200.0, float(spec.get("shadow_h", 420.0))))
        base_rim = max(2.0, min(8.0, float(spec.get("base_rim", 3.6))))
        led_arm = bool(spec.get("led_arm", True))
        auto_br = bool(spec.get("auto_bridges", True))
        br_w = float(spec.get("bridge_mm", 1.6))
        flat_pack = bool(spec.get("flat_pack", False))
        base_col = str(spec.get("base_color") or "#EF4444")

        hw, hh = frame_w * 0.5, frame_h * 0.5
        res_u, res_d = 96, 44
        total_bridges = 0

        def _raycast_side(side: str, span: float) -> Any:
            # Grid: row 0 -> z = box_d (front), row res_d-1 -> z = 0 (wall)
            us = np.linspace(-span * 0.5, span * 0.5, res_u)
            zs = np.linspace(box_d, 0.0, res_d)
            UU, ZZ = np.meshgrid(us, zs)
            # Ray from L=(0,0,led_z) through wall point (xw, yw, ZZ) to wall z=0
            s_wall = led_z / np.maximum(0.5, led_z - ZZ)
            if side == "top":
                Xw = s_wall * UU
                Yw = s_wall * hh
            elif side == "bottom":
                Xw = s_wall * UU
                Yw = s_wall * (-hh)
            elif side == "right":
                Xw = s_wall * hw
                Yw = s_wall * UU
            else:
                Xw = s_wall * (-hw)
                Yw = s_wall * UU

            # Map (Xw, Yw) in [-shadow_w/2, shadow_w/2] x [-shadow_h/2, shadow_h/2] -> pixel coords
            ix = np.round((Xw / shadow_w + 0.5) * (sw - 1)).astype(np.int32)
            iy = np.round((0.5 - Yw / shadow_h) * (sh - 1)).astype(np.int32)
            valid = (ix >= 0) & (ix < sw) & (iy >= 0) & (iy < sh)
            out = np.zeros((res_d, res_u), dtype=np.uint8)
            out[valid] = sil[iy[valid], ix[valid]]
            # Support-Free Solid Skyline (zero floating regions / zero overhangs in 1-Piece print!)
            support_free = bool(spec.get("support_free_walls", not flat_pack))
            if support_free:
                # Fill downward from highest silhouette pixel to Z=0 so every wall column rests on the plate
                out = np.maximum.accumulate(out, axis=0)
                # Remove isolated 1-column needle spikes (3-col majority smoothing)
                if res_u >= 5:
                    pad_u = np.pad(out, ((0, 0), (1, 1)), mode="edge")
                    out = ((pad_u[:, :-2] + pad_u[:, 1:-1] + pad_u[:, 2:]) >= 2).astype(np.uint8)
                    out = np.maximum.accumulate(out, axis=0)
            # Always keep a solid base mounting strip near z = 0..base_rim so every wall stays anchored!
            rim_rows = max(2, int(round(base_rim / max(1.0, box_d) * res_d)))
            out[res_d - rim_rows :, :] = 1
            return out

        # Build backplate frame (with card/photo recess + mounting keyhole + optional central LED arm)
        back_mb = MeshBuilder()
        back_t = 2.6
        # Subdivide backplate into 4x4 grid to avoid large diagonal canvas sorting triangles (0 open edges)
        nx_b, ny_b = 4, 4
        dx_b, dy_b = frame_w / nx_b, frame_h / ny_b
        for ix_b in range(nx_b):
            for iy_b in range(ny_b):
                x0b = -hw + ix_b * dx_b
                x1b = -hw + (ix_b + 1) * dx_b
                y0b = -hh + iy_b * dy_b
                y1b = -hh + (iy_b + 1) * dy_b
                back_mb.add_box(x0b, y0b, 0.0, x1b, y1b, back_t)
        # Card/photo retention lip rails on left/right/bottom
        lip = 3.2
        back_mb.add_box(-hw, -hh, back_t, -hw + wall_t + lip, hh, back_t + 2.4)
        back_mb.add_box(hw - wall_t - lip, -hh, back_t, hw, hh, back_t + 2.4)
        back_mb.add_box(-hw, -hh, back_t, hw, -hh + wall_t + lip, back_t + 2.4)

        if led_arm:
            # Optically recessed Ø7.3mm (5mm LED press-fit bore) post: stops below led_z so its shadow stays 100% inside backplate!
            arm_w = 3.4
            back_mb.add_box(-arm_w * 0.5, -hh, back_t, arm_w * 0.5, 0.0, back_t + 2.4)
            post_r_out = 3.65
            opt_recess = max(7.0, (post_r_out * led_z) / max(12.0, min(hw, hh) * 0.82))
            post_top = max(back_t + 6.0, led_z - opt_recess)
            back_mb.add_ring_prism(circle_ring(0, 0, post_r_out, 28), circle_ring(0, 0, 2.60, 28), back_t + 2.4, post_top)

        side_span = (frame_h - 2.0 * wall_t) if flat_pack else frame_h
        wall_specs = [
            ("Wall_Top", "top", frame_w),
            ("Wall_Bottom", "bottom", frame_w),
            ("Wall_Left", "left", side_span),
            ("Wall_Right", "right", side_span),
        ]

        assemblies: List[Dict[str, Any]] = []
        if flat_pack:
            vb, tb = back_mb.to_numpy()
            assemblies.append({"name": "Frame_Backplate", "parts": [("Backplate", base_col, vb, tb)], "tx": 0.0, "ty": 0.0})
            for wname, side, span in wall_specs:
                g = _raycast_side(side, span)
                vw, tw, br = _sample_wall_grid(sil, span, box_d, g, wall_t, auto_br, br_w)
                total_bridges += br
                if len(tw) > 0:
                    assemblies.append({"name": wname, "parts": [(wname, base_col, vw, tw)], "tx": 0.0, "ty": 0.0})
            packed, nest_meta = AnamorphicShadowEngine.nest_assemblies(assemblies, gap_mm=6.0)
            tot_tris = sum(int(len(p[3])) for a in packed for p in a["parts"])
            tot_open = sum(MeshBuilder.count_open_edges(p[3]) for a in packed for p in a["parts"])
            tot_vol = sum(MeshBuilder.estimate_volume_cm3(p[2], p[3]) for a in packed for p in a["parts"])
            return packed, {
                "tris": tot_tris, "open_edges": tot_open, "volume_cm3": round(tot_vol, 2),
                "bridges": total_bridges, "nest": nest_meta, "flat_pack": True, "colors": 1,
                "wall_shadow_cm": [round(shadow_w / 10.0, 1), round(shadow_h / 10.0, 1)],
            }

        # Assembled 1-Piece Frame
        for wname, side, span in wall_specs:
            g = _raycast_side(side, span)
            vw, tw, br = _sample_wall_grid(sil, span, box_d, g, wall_t, auto_br, br_w)
            total_bridges += br
            if len(tw) > 0:
                v3 = _transform_wall_to_3d(vw, side, frame_w, frame_h, wall_t)
                t3 = _fix_winding_if_mirrored(v3, tw, side)
                back_mb.add_numpy(v3, t3)

        vf, tf = back_mb.to_numpy()
        asm = [{"name": "WallShadowFrame", "parts": [("ShadowFrame", base_col, vf, tf)], "tx": 0.0, "ty": 0.0}]
        return asm, {
            "tris": int(len(tf)),
            "open_edges": MeshBuilder.count_open_edges(tf),
            "volume_cm3": round(MeshBuilder.estimate_volume_cm3(vf, tf), 2),
            "bridges": total_bridges,
            "flat_pack": False,
            "colors": 1,
            "wall_shadow_cm": [round(shadow_w / 10.0, 1), round(shadow_h / 10.0, 1)],
        }

    @staticmethod
    def build_projector_box(spec: Dict[str, Any]) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
        """Mode 2: Tabletop Anamorphic Portrait / Stencil Projector Box (1-Color Stencil+Bridges OR 2-Color AMS Clear+Black)."""
        sil = _decode_mask(spec.get("mask"))
        sh, sw = sil.shape
        box_w = max(60.0, min(200.0, float(spec.get("frame_w", 120.0))))
        box_h = max(45.0, min(160.0, float(spec.get("frame_h", 75.0))))
        box_d = max(35.0, min(120.0, float(spec.get("box_depth", 58.0))))
        wall_t = max(1.8, min(4.0, float(spec.get("wall_mm", 2.4))))
        tilt_deg = max(0.0, min(55.0, float(spec.get("tilt_deg", 0.0))))
        mask_mode = str(spec.get("mask_mode", "ams_clear"))  # "stencil" or "ams_clear"
        led_type = str(spec.get("led_type", "led_5mm"))
        auto_br = bool(spec.get("auto_bridges", True))
        br_w = float(spec.get("bridge_mm", 1.5))
        base_col = str(spec.get("base_color") or "#1E293B")
        clear_col = str(spec.get("clear_color") or "#E2E8F0")
        mask_col = str(spec.get("mask_color") or "#0F172A")

        # 1) Projector Housing Box (printed upright on Z=0 with open top/front slide slot + LED cradle at rear)
        hw, hd = box_w * 0.5, box_d * 0.5
        house_mb = MeshBuilder()
        # Base floor
        house_mb.add_box(-hw, -hd, 0.0, hw, hd, 3.0)
        # Left, right, back, and front low lip walls
        house_mb.add_box(-hw, -hd, 3.0, -hw + wall_t, hd, box_h)
        house_mb.add_box(hw - wall_t, -hd, 3.0, hw, hd, box_h)
        house_mb.add_box(-hw, -hd, 3.0, hw, -hd + wall_t, box_h)
        # Low 3.2mm front retention lip (matches slide's bottom border so 0% of the artwork is ever cropped!)
        house_mb.add_box(-hw, hd - wall_t, 3.0, hw, hd, 6.2)
        # Snug 2.4mm slide-in guide rails near front face (clean slip-fit for 1.4mm AMS Clear & 1.8mm Stencil slides)
        rail_y = hd - wall_t - 2.4
        house_mb.add_box(-hw + wall_t, rail_y - 2.0, 3.0, -hw + wall_t + 3.2, rail_y, box_h)
        house_mb.add_box(hw - wall_t - 3.2, rail_y - 2.0, 3.0, hw - wall_t, rail_y, box_h)
        # LED Holder Cradle near rear wall (y = -hd + 14)
        led_y = -hd + 14.0
        if led_type == "tealight":
            house_mb.add_ring_prism(circle_ring(0, led_y, 21.5, 36), circle_ring(0, led_y, 19.2, 36), 3.0, 12.0)
        elif led_type == "cob_10mm":
            house_mb.add_ring_prism(circle_ring(0, led_y, 8.5, 28), circle_ring(0, led_y, 5.4, 28), 3.0, 14.0)
        else:
            house_mb.add_ring_prism(circle_ring(0, led_y, 5.5, 28), circle_ring(0, led_y, 2.65, 28), 3.0, 16.0)

        # 2) Compute Anamorphic Pre-Distorted Slide Mask (warped for upward projection angle tilt_deg!)
        slide_w = box_w - 2.0 * wall_t - 0.8
        slide_h = box_h - 4.0
        res_x, res_y = 112, 84
        # Anamorphic keystone compensation: top of slide is closer/further depending on tilt angle
        k_factor = math.tan(math.radians(tilt_deg)) * 0.55
        uu = np.linspace(-1.0, 1.0, res_x)
        vv = np.linspace(1.0, -1.0, res_y)  # row 0 = top
        UU, VV = np.meshgrid(uu, vv)
        # Pre-distort width along vertical axis so upward angled projection lands rectangular on wall
        scale_v = 1.0 + k_factor * (0.5 * (VV + 1.0))
        src_u = UU * scale_v
        src_v = VV
        ix = np.round((src_u * 0.5 + 0.5) * (sw - 1)).astype(np.int32)
        iy = np.round((0.5 - src_v * 0.5) * (sh - 1)).astype(np.int32)
        valid = (ix >= 0) & (ix < sw) & (iy >= 0) & (iy < sh)
        warped = np.zeros((res_y, res_x), dtype=np.uint8)
        warped[valid] = sil[iy[valid], ix[valid]]

        # Add clean solid border frame around the slide
        warped[:3, :] = 1
        warped[-3:, :] = 1
        warped[:, :3] = 1
        warped[:, -3:] = 1

        vh, th = house_mb.to_numpy()
        assemblies: List[Dict[str, Any]] = [
            {"name": "Projector_Housing", "parts": [("Housing", base_col, vh, th)], "tx": 0.0, "ty": 0.0}
        ]

        bridges_added = 0
        if mask_mode == "ams_clear":
            # 2-Color AMS Slide: 0.5mm Clear Carrier Window + 0.9mm Opaque Black Portrait/Mask on top (ZERO floating islands!)
            clear_mb = MeshBuilder()
            clear_mb.add_box(-slide_w * 0.5, 0.0, 0.0, slide_w * 0.5, slide_h, 0.5)
            vc, tc = clear_mb.to_numpy()
            vm, tm, _ = _sample_wall_grid(sil, slide_w, slide_h, warped, 0.9, auto_bridges=False)
            if len(vm) > 0:
                vm = vm.copy()
                vm[:, 2] += 0.5
            slide_parts: List[MeshPart] = [("Clear_Carrier_0.5mm", clear_col, vc, tc)]
            if len(tm) > 0:
                slide_parts.append(("Opaque_Shadow_Mask", mask_col, vm, tm))
            assemblies.append({"name": "AMS_Portrait_Slide", "parts": slide_parts, "tx": 0.0, "ty": 0.0})
            colors_cnt = 3
        else:
            # 1-Color Stencil Cutout Slide with Auto-Bridges
            vm, tm, bridges_added = _sample_wall_grid(sil, slide_w, slide_h, warped, 1.8, auto_bridges=auto_br, bridge_w_mm=br_w)
            assemblies.append({"name": "Stencil_Shadow_Slide", "parts": [("Stencil_Slide", mask_col, vm, tm)], "tx": 0.0, "ty": 0.0})
            colors_cnt = 2

        packed, nest_meta = AnamorphicShadowEngine.nest_assemblies(assemblies, gap_mm=8.0)
        tot_tris = sum(int(len(p[3])) for a in packed for p in a["parts"])
        tot_open = sum(MeshBuilder.count_open_edges(p[3]) for a in packed for p in a["parts"])
        tot_vol = sum(MeshBuilder.estimate_volume_cm3(p[2], p[3]) for a in packed for p in a["parts"])
        proj_w_cm = round(slide_w * (2.6 + tilt_deg * 0.04) / 10.0, 1)
        proj_h_cm = round(slide_h * (2.6 + tilt_deg * 0.05) / 10.0, 1)
        return packed, {
            "tris": tot_tris,
            "open_edges": tot_open,
            "volume_cm3": round(tot_vol, 2),
            "bridges": bridges_added,
            "nest": nest_meta,
            "colors": colors_cnt,
            "wall_shadow_cm": [proj_w_cm, proj_h_cm],
        }

    @staticmethod
    def build_preview_payload(assemblies: Sequence[Dict[str, Any]], meta: Dict[str, Any], material: str = "PLA", max_tris: int = 3800) -> Dict[str, Any]:
        """Serialize assemblies into 100% JSON-safe (pure Python float/int) 3D viewport payload."""
        flat_parts: List[MeshPart] = []
        for asm in assemblies:
            tx = float(asm.get("tx", 0.0))
            ty = float(asm.get("ty", 0.0))
            for pname, color, v_in, t_in in asm.get("parts") or []:
                v = np.asarray(v_in, dtype=np.float32).copy()
                t = np.asarray(t_in, dtype=np.int32)
                if len(v) == 0 or len(t) == 0:
                    continue
                v[:, 0] += tx
                v[:, 1] += ty
                flat_parts.append((pname, color, v, t))

        if not flat_parts:
            return {"parts": [], "bounds": [0.0, 0.0, 0.0, 1.0, 1.0, 1.0], "dims_mm": [0.0, 0.0, 0.0], "grams": 0.0, "material": material, "tris": 0, "open_edges": 0, "bridges": 0}

        cat = np.concatenate([p[2] for p in flat_parts], axis=0)
        mn = [float(cat[:, i].min()) for i in range(3)]
        mx = [float(cat[:, i].max()) for i in range(3)]
        dims = [round(mx[i] - mn[i], 1) for i in range(3)]
        tot_tris = sum(int(len(p[3])) for p in flat_parts)
        step = max(1, int(math.ceil(tot_tris / max(400, int(max_tris)))))

        out_parts: List[Dict[str, Any]] = []
        for pname, color, v, t in flat_parts:
            t_sub = t if (step <= 1 or len(t) <= 350) else t[::step]
            used, inv = np.unique(t_sub.reshape(-1), return_inverse=True)
            v_sub = v[used]
            t_remap = inv.reshape(-1, 3)
            out_parts.append({
                "name": str(pname),
                "color": str(color),
                "verts": [[round(float(r[0]), 2), round(float(r[1]), 2), round(float(r[2]), 2)] for r in v_sub],
                "tris": [[int(r[0]), int(r[1]), int(r[2])] for r in t_remap],
            })

        vol_cm3 = float(meta.get("volume_cm3", 0.0))
        density = MATERIAL_DENSITY.get(material.upper(), 1.24)
        grams = round(max(1.0, vol_cm3 * density * 0.65), 1)
        return {
            "parts": out_parts,
            "bounds": [round(x, 2) for x in (mn + mx)],
            "dims_mm": dims,
            "volume_cm3": round(vol_cm3, 2),
            "grams": grams,
            "material": material.upper(),
            "tris": int(meta.get("tris", tot_tris)),
            "open_edges": int(meta.get("open_edges", 0)),
            "bridges": int(meta.get("bridges", 0)),
            "colors": int(meta.get("colors", 1)),
            "wall_shadow_cm": meta.get("wall_shadow_cm", [45.0, 40.0]),
        }

    @staticmethod
    def nest_assemblies(assemblies: Sequence[Dict[str, Any]], gap_mm: float = 6.0, bed_w: float = 256.0, bed_h: float = 256.0) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
        valid: List[Dict[str, Any]] = []
        gap = max(2.0, float(gap_mm))
        usable_w = max(80.0, float(bed_w) - 20.0)
        usable_h = max(80.0, float(bed_h) - 20.0)
        scale = 10
        max_dim = 0.0

        for idx, asm in enumerate(assemblies):
            parts = asm.get("parts") or []
            all_v = [np.asarray(p[2], dtype=np.float32) for p in parts if len(p[2]) > 0]
            if not all_v:
                continue
            cat = np.concatenate(all_v, axis=0)
            mnx, mny, mnz = float(cat[:, 0].min()), float(cat[:, 1].min()), float(cat[:, 2].min())
            mxx, mxy = float(cat[:, 0].max()), float(cat[:, 1].max())
            w = max(1.0, mxx - mnx)
            h = max(1.0, mxy - mny)
            pw = int(math.ceil((w + gap) * scale))
            ph = int(math.ceil((h + gap) * scale))
            max_dim = max(max_dim, w + gap, h + gap)
            valid.append({"idx": idx, "name": str(asm.get("name", f"Part_{idx + 1}")), "parts": parts, "mnx": mnx, "mny": mny, "mnz": mnz, "w": w, "h": h, "pw": pw, "ph": ph})

        if not valid:
            return [], {"engine": "none", "packed": 0, "plate_mm": [0.0, 0.0]}

        placements: Dict[int, Tuple[float, float, bool]] = {}
        engine = "shelf"
        if _new_packer is not None:
            bw_u = max(usable_w, max_dim + 4.0)
            bh_u = max(usable_h, max_dim + 4.0)
            packer = _new_packer(rotation=True)
            for it in valid:
                packer.add_rect(it["pw"], it["ph"], rid=it["idx"])
            packer.add_bin(int(math.ceil(bw_u * scale)), int(math.ceil(bh_u * scale)), count=4)
            packer.pack()
            rects = packer.rect_list()
            if len(rects) == len(valid):
                engine = "rectpack"
                by_idx = {it["idx"]: it for it in valid}
                for b_idx, rx, ry, rw, rh, rid in rects:
                    it = by_idx[rid]
                    rot = (rw != it["pw"] and rh == it["pw"])
                    placements[rid] = (b_idx * (bw_u + gap * 2.0) + rx / scale, ry / scale, rot)

        if len(placements) != len(valid):
            engine = "shelf"
            placements.clear()
            max_rw = max(usable_w, max_dim + 4.0)
            cx = cy = rh_row = 0.0
            for it in sorted(valid, key=lambda x: -x["h"]):
                if cx > 0.0 and cx + it["w"] + gap > max_rw:
                    cx = 0.0
                    cy += rh_row + gap
                    rh_row = 0.0
                placements[it["idx"]] = (cx, cy, False)
                cx += it["w"] + gap
                rh_row = max(rh_row, it["h"])

        packed: List[Dict[str, Any]] = []
        for it in valid:
            ox, oy, rot = placements[it["idx"]]
            w_eff = it["h"] if rot else it["w"]
            h_eff = it["w"] if rot else it["h"]
            norm_parts: List[MeshPart] = []
            for pname, color, v_in, t_in in it["parts"]:
                v = np.asarray(v_in, dtype=np.float32).copy()
                v[:, 0] -= it["mnx"]
                v[:, 1] -= it["mny"]
                v[:, 2] -= it["mnz"]
                if rot:
                    vx_o, vy_o = v[:, 0].copy(), v[:, 1].copy()
                    v[:, 0] = -vy_o + it["h"]
                    v[:, 1] = vx_o
                norm_parts.append((pname, color, v, np.asarray(t_in, dtype=np.int32)))
            packed.append({"name": it["name"], "parts": norm_parts, "tx": float(ox), "ty": float(oy), "w": w_eff, "h": h_eff})

        min_x = min(p["tx"] for p in packed)
        max_x = max(p["tx"] + p["w"] for p in packed)
        min_y = min(p["ty"] for p in packed)
        max_y = max(p["ty"] + p["h"] for p in packed)
        dx = -0.5 * (min_x + max_x)
        dy = -0.5 * (min_y + max_y)
        for p in packed:
            p["tx"] = round(p["tx"] + dx, 3)
            p["ty"] = round(p["ty"] + dy, 3)
        return packed, {"engine": engine, "packed": len(packed), "plate_mm": [round(max_x - min_x, 1), round(max_y - min_y, 1)]}

    @staticmethod
    def export_assemblies_3mf_bytes(assemblies: Sequence[Dict[str, Any]], title: str = "AnamorphicShadow") -> bytes:
        color_list: List[str] = []
        color_map: Dict[str, int] = {}

        def _cid(hex_c: str) -> int:
            c = str(hex_c or "#EF4444").strip().upper()
            if not c.startswith("#"):
                c = "#" + c
            if len(c) == 7:
                c += "FF"
            if len(c) != 9:
                c = "#EF4444FF"
            if c not in color_map:
                color_map[c] = len(color_list)
                color_list.append(c)
            return color_map[c]

        obj_blocks: List[str] = []
        # Compute live build-plate center when OrcaSlicer preset_bundle is available
        bed_cx, bed_cy = 110.0, 110.0
        has_live_bundle = False
        try:
            if orca and hasattr(orca, "host") and hasattr(orca.host, "preset_bundle"):
                _b = orca.host.preset_bundle()
                if _b is not None:
                    has_live_bundle = True
                    _pa = _b.full_config_value("printable_area")
                    if isinstance(_pa, (list, tuple)) and _pa:
                        _xs, _ys = [], []
                        for _pt in _pa:
                            _s = str(_pt).strip()
                            if "x" in _s:
                                _a, _b2 = _s.split("x", 1)
                                _xs.append(float(_a)); _ys.append(float(_b2))
                        if _xs and _ys:
                            bed_cx = 0.5 * (min(_xs) + max(_xs))
                            bed_cy = 0.5 * (min(_ys) + max(_ys))
        except Exception:
            pass

        # Compute overall XY center of all assemblies so centering on bed keeps relative spacing exact
        all_min_x, all_max_x, all_min_y, all_max_y = 1e9, -1e9, 1e9, -1e9
        for asm in assemblies:
            atx, aty = float(asm.get("tx", 0.0)), float(asm.get("ty", 0.0))
            for _, _, v_in, t_in in asm.get("parts") or []:
                va = np.asarray(v_in, dtype=np.float32)
                if len(va) > 0 and len(t_in) > 0:
                    all_min_x = min(all_min_x, float(va[:, 0].min()) + atx)
                    all_max_x = max(all_max_x, float(va[:, 0].max()) + atx)
                    all_min_y = min(all_min_y, float(va[:, 1].min()) + aty)
                    all_max_y = max(all_max_y, float(va[:, 1].max()) + aty)
        off_x = (bed_cx - 0.5 * (all_min_x + all_max_x)) if (has_live_bundle and all_max_x > all_min_x) else 0.0
        off_y = (bed_cy - 0.5 * (all_min_y + all_max_y)) if (has_live_bundle and all_max_y > all_min_y) else 0.0

        build_items: List[str] = []
        ms_objects: List[str] = []
        next_oid = 2

        for asm in assemblies:
            parts = asm.get("parts") or []
            tx = float(asm.get("tx", 0.0)) + off_x
            ty = float(asm.get("ty", 0.0)) + off_y
            asm_name = str(asm.get("name", title)).replace('"', "_").replace("<", "_").replace(">", "_").replace("&", "_")
            comp_ids: List[int] = []
            comp_meta: List[Tuple[int, str, int]] = []
            for pname, color, v_in, t_in in parts:
                v = np.asarray(v_in, dtype=np.float32)
                t = np.asarray(t_in, dtype=np.int32)
                if len(v) == 0 or len(t) == 0:
                    continue
                oid = next_oid
                next_oid += 1
                pidx = _cid(color)
                safe_p = str(pname).replace('"', "_").replace("<", "_").replace(">", "_").replace("&", "_")
                v_l = [f'          <vertex x="{x:.4f}" y="{y:.4f}" z="{z:.4f}" />' for x, y, z in v]
                t_l = [f'          <triangle v1="{int(a)}" v2="{int(b)}" v3="{int(c)}" pid="1" p1="{pidx}" />' for a, b, c in t]
                obj_blocks.append(
                    f'    <object id="{oid}" name="{safe_p}" type="model">\n'
                    f'      <mesh><vertices>\n' + "\n".join(v_l) + '\n      </vertices><triangles>\n' + "\n".join(t_l) + '\n      </triangles></mesh>\n'
                    f'    </object>'
                )
                comp_ids.append(oid)
                comp_meta.append((oid, safe_p, pidx + 1))

            if not comp_ids:
                continue
            tf = f' transform="1 0 0 0 1 0 0 0 1 {tx:.4f} {ty:.4f} 0.0000"'
            if len(comp_ids) == 1:
                oid0, nm0, ex0 = comp_meta[0]
                build_items.append(f'    <item objectid="{oid0}"{tf} />')
                ms_objects.append(
                    f'  <object id="{oid0}">\n'
                    f'    <metadata key="name" value="{nm0}"/>\n'
                    f'    <metadata key="extruder" value="{ex0}"/>\n'
                    f'    <part id="{oid0}" subtype="normal_part">\n'
                    f'      <metadata key="name" value="{nm0}"/>\n'
                    f'      <metadata key="extruder" value="{ex0}"/>\n'
                    f'    </part>\n  </object>'
                )
            else:
                asm_oid = next_oid
                next_oid += 1
                comps = "\n".join(f'        <component objectid="{cid}" />' for cid in comp_ids)
                obj_blocks.append(
                    f'    <object id="{asm_oid}" name="{asm_name}" type="model">\n'
                    f'      <components>\n{comps}\n      </components>\n'
                    f'    </object>'
                )
                build_items.append(f'    <item objectid="{asm_oid}"{tf} />')
                p_xml = "\n".join(
                    f'    <part id="{cid}" subtype="normal_part">\n'
                    f'      <metadata key="name" value="{cnm}"/>\n'
                    f'      <metadata key="extruder" value="{cex}"/>\n'
                    f'    </part>' for cid, cnm, cex in comp_meta
                )
                ms_objects.append(
                    f'  <object id="{asm_oid}">\n'
                    f'    <metadata key="name" value="{asm_name}"/>\n'
                    f'{p_xml}\n  </object>'
                )

        if not color_list:
            color_list.append("#EF4444FF")
        c_xml = "\n".join(f'      <m:color color="{c}" />' for c in color_list)
        pal_hex = [c[:7] for c in color_list]
        proj_cfg = None
        if has_live_bundle:
            try:
                bundle = orca.host.preset_bundle()
                if bundle is not None:
                    n_col = max(1, len(pal_hex))
                    fil_names = list(bundle.current_filament_preset_names() or [])
                    orig_fil_n = len(fil_names)
                    target_n = max(orig_fil_n, n_col)
                    _PFX = (
                        "filament_", "hot_plate_", "cool_plate_", "eng_plate_", "textured_plate_",
                        "nozzle_temperature", "fan_", "overhang_fan_", "close_fan_", "full_fan_",
                        "slow_down_", "reduce_fan_", "additional_cooling_", "pressure_advance",
                        "enable_pressure_advance", "activate_air_filtration", "during_print_exhaust_",
                        "complete_print_exhaust_", "chamber_temperature", "default_filament_",
                        "compatible_printers", "supertack_plate_",
                    )
                    _EX = ("temperature_vitrification", "required_nozzle_HRC")
                    def _is_pf(k: str) -> bool: return k.startswith(_PFX) or k in _EX
                    def _pad_sv(s: str, cn: int, wn: int) -> str:
                        if wn <= cn or cn <= 0: return s
                        for sep in (";", ","):
                            ps = s.split(sep)
                            if len(ps) == cn: return sep.join(ps + [ps[-1]] * (wn - cn))
                        return s
                    cfg: Dict[str, Any] = {}
                    for k in (bundle.full_config_keys() or []):
                        try: v = bundle.full_config_value(k)
                        except Exception: continue
                        if v is None: continue
                        if isinstance(v, (list, tuple)):
                            lst = [str(x) for x in v]
                            if orig_fil_n > 0 and len(lst) == orig_fil_n and _is_pf(k):
                                lst = lst + [lst[-1]] * max(0, target_n - len(lst))
                            cfg[k] = lst
                        elif isinstance(v, bool):
                            cfg[k] = "1" if v else "0"
                        else:
                            sv = str(v)
                            if target_n > orig_fil_n > 0 and _is_pf(k):
                                sv = _pad_sv(sv, orig_fil_n, target_n)
                            cfg[k] = sv
                    ex_cols = cfg.get("filament_colour")
                    final_cols = list(ex_cols[:target_n]) if (isinstance(ex_cols, list) and len(ex_cols) >= target_n) else [pal_hex[i % n_col] for i in range(target_n)]
                    for idx, hx in enumerate(pal_hex):
                        final_cols[idx] = hx
                    cfg["filament_colour"] = final_cols
                    if fil_names:
                        cfg["filament_settings_id"] = (list(fil_names) + [fil_names[-1]] * max(0, target_n - len(fil_names)))[:target_n]
                    try:
                        prn = bundle.current_printer_preset()
                        if prn and getattr(prn, "name", ""): cfg["printer_settings_id"] = str(prn.name)
                    except Exception: pass
                    try:
                        proc = bundle.current_process_preset()
                        if proc and getattr(proc, "name", ""): cfg["print_settings_id"] = str(proc.name)
                    except Exception: pass
                    if "filament_multi_colour" in cfg:
                        cfg["filament_multi_colour"] = ";".join(final_cols)
                    proj_cfg = json.dumps(cfg, indent=4, ensure_ascii=False)
            except Exception:
                proj_cfg = None

        model_xml = (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<model unit="millimeter" xml:lang="en-US" xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02" xmlns:m="http://schemas.microsoft.com/3dmanufacturing/material/2015/02">\n'
            '  <resources>\n    <m:colorgroup id="1">\n' + c_xml + '\n    </m:colorgroup>\n'
            + "\n".join(obj_blocks) + '\n  </resources>\n  <build>\n' + "\n".join(build_items) + '\n  </build>\n</model>\n'
        )
        ms_xml = '<?xml version="1.0" encoding="UTF-8"?>\n<config>\n' + "\n".join(ms_objects) + '\n</config>\n'
        ct_xml = '<?xml version="1.0" encoding="UTF-8"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Default Extension="model" ContentType="application/vnd.ms-package.3dmanufacturing-3dmodel+xml"/><Default Extension="config" ContentType="text/xml"/></Types>'
        rels_xml = '<?xml version="1.0" encoding="UTF-8"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Target="/3D/3dmodel.model" Id="rel0" Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"/></Relationships>'
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            zf.writestr("[Content_Types].xml", ct_xml)
            zf.writestr("_rels/.rels", rels_xml)
            zf.writestr("3D/3dmodel.model", model_xml)
            zf.writestr("Metadata/model_settings.config", ms_xml)
            if proj_cfg:
                zf.writestr("Metadata/project_settings.config", proj_cfg)
        return buf.getvalue()

    @staticmethod
    def export_assemblies_stl_bytes(assemblies: Sequence[Dict[str, Any]]) -> bytes:
        merged_v, merged_t = [], []
        off = 0
        for asm in assemblies:
            tx, ty = float(asm.get("tx", 0.0)), float(asm.get("ty", 0.0))
            for _, _, v_in, t_in in asm.get("parts") or []:
                v = np.asarray(v_in, dtype=np.float32).copy()
                t = np.asarray(t_in, dtype=np.int32)
                if len(t) == 0:
                    continue
                v[:, 0] += tx
                v[:, 1] += ty
                merged_v.append(v)
                merged_t.append(t + off)
                off += len(v)
        if not merged_t:
            return b""
        v = np.concatenate(merged_v, axis=0)
        t = np.concatenate(merged_t, axis=0)
        out = io.BytesIO()
        out.write(f"Orca Anamorphic Shadow Studio v{PLUGIN_VERSION}".encode("ascii")[:80].ljust(80, b"\x00"))
        out.write(struct.pack("<I", len(t)))
        v0, v1, v2 = v[t[:, 0]], v[t[:, 1]], v[t[:, 2]]
        n = np.cross(v1 - v0, v2 - v0)
        nl = np.linalg.norm(n, axis=1, keepdims=True)
        n = np.where(nl > 1e-9, n / np.maximum(nl, 1e-9), 0.0)
        rec = np.zeros(len(t), dtype=[("n", "<f4", 3), ("v0", "<f4", 3), ("v1", "<f4", 3), ("v2", "<f4", 3), ("attr", "<u2")])
        rec["n"], rec["v0"], rec["v1"], rec["v2"] = n, v0, v1, v2
        out.write(rec.tobytes())
        return out.getvalue()


# =============================================================================
# 3. Controller & Dual-View Ultrawide Dark-Mode UI (Shadow Sim + 3D Viewport)
# =============================================================================
def detect_host_lang() -> str:
    try:
        lg = ""
        if orca and hasattr(orca, "host") and hasattr(orca.host, "app_language"):
            lg = str(orca.host.app_language() or "").lower()
        elif orca and hasattr(orca, "get_language"):
            lg = str(orca.get_language() or "").lower()
        for code in ("pt", "es", "de", "fr", "zh", "ja"):
            if lg.startswith(code):
                return code
    except Exception:
        pass
    return "en"


class AnamorphicShadowController:
    def _build(self, spec: Dict[str, Any]) -> Tuple[List[Dict[str, Any]], Dict[str, Any], str]:
        mode = str(spec.get("mode", "wall_frame"))
        if mode == "projector_box":
            asms, meta = AnamorphicShadowEngine.build_projector_box(spec)
            fname = f"shadow_projector_{spec.get('mask_mode', 'ams_clear')}"
        else:
            asms, meta = AnamorphicShadowEngine.build_wall_shadow_frame(spec)
            fname = "wall_shadow_frame_flatpack" if spec.get("flat_pack") else "wall_shadow_frame"
        return asms, meta, fname

    def handle_message(self, raw_msg: Any, post_fn: Any) -> Dict[str, Any]:
        t0 = time.perf_counter()
        try:
            msg = json.loads(raw_msg) if isinstance(raw_msg, str) else dict(raw_msg or {})
            action = str(msg.get("action", "preview_3d"))
            asms, meta, fname = self._build(msg)

            if action == "preview_3d":
                bundle = AnamorphicShadowEngine.build_preview_payload(asms, meta, str(msg.get("material", "PLA")))
                bundle["type"] = "preview_ready"
                bundle["ok"] = True
                bundle["elapsed_ms"] = round((time.perf_counter() - t0) * 1000.0, 1)
                post_fn(bundle)
                return bundle

            fmt = str(msg.get("format", "3mf")).lower()
            if fmt == "stl":
                raw, ext, mime = AnamorphicShadowEngine.export_assemblies_stl_bytes(asms), "stl", "application/octet-stream"
            else:
                raw, ext, mime = AnamorphicShadowEngine.export_assemblies_3mf_bytes(asms, fname), "3mf", "application/vnd.ms-package.3dmanufacturing-3dmodel+xml"
            res = {
                "type": "export_ready",
                "ok": True,
                "filename": f"{fname}.{ext}",
                "mime": mime,
                "b64": base64.b64encode(raw).decode("ascii"),
                "meta": meta,
                "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 1),
            }
            post_fn(res)
            return res
        except Exception as exc:
            err = {"type": "error", "ok": False, "message": str(exc)}
            post_fn(err)
            return err


PANEL_HTML = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>Orca Anamorphic Shadow Studio</title>
<style>
:root{color-scheme:dark;--bg:#080d18;--panel:#0f172a;--card:#142038;--border:#243554;--fg:#e2e8f0;--muted:#94a3b8;--pri:#f97316;--amber:#fbbf24;}
*{box-sizing:border-box;font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;}
html,body{margin:0;padding:0;height:100%;background:var(--bg) !important;color:var(--fg) !important;font-size:12px;overflow:hidden;}
.app{display:flex;flex-direction:column;height:100vh;width:100%;}
.topbar{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:7px 12px;background:#0c1426;border-bottom:1px solid var(--border);flex-shrink:0;flex-wrap:wrap;}
.brand{display:flex;align-items:center;gap:8px;}
.brand h1{margin:0;font-size:13.5px;font-weight:800;color:#f8fafc !important;}
.badge{font-size:10px;padding:2px 7px;border-radius:99px;background:#431407;color:#fdba74;border:1px solid #ea580c;font-weight:700;}
.recipes{display:flex;align-items:center;gap:6px;padding:5px 12px;background:#0b1222;border-bottom:1px solid #1b2842;overflow-x:auto;flex-shrink:0;}
.recipes-lbl{font-size:10px;font-weight:700;color:var(--muted);text-transform:uppercase;letter-spacing:0.5px;white-space:nowrap;}
.chip{background:#15223a;color:#cbd5e1;border:1px solid #283c60;border-radius:99px;padding:3px 9px;font-size:11px;cursor:pointer;white-space:nowrap;}
.chip:hover,.chip.active{background:#7c2d12;border-color:#fb923c;color:#ffedd5;}
.main{display:grid;grid-template-columns:1fr 375px;flex:1;min-height:0;overflow:hidden;}
@media(max-width:860px){.main{grid-template-columns:1fr;grid-template-rows:44vh 1fr;}}
.stage{display:flex;flex-direction:column;border-right:1px solid var(--border);min-height:0;background:#060a13;}
.vp-bar{display:flex;align-items:center;justify-content:space-between;gap:6px;padding:6px 10px;background:rgba(11,17,32,0.85);border-bottom:1px solid var(--border);flex-wrap:wrap;}
.vp-btns{display:flex;gap:4px;flex-wrap:wrap;}
.vbtn{background:#162238;color:#cbd5e1;border:1px solid #293c5e;border-radius:6px;padding:3px 8px;font-size:11px;font-weight:600;cursor:pointer;}
.vbtn:hover,.vbtn.active{background:#ea580c;border-color:#fb923c;color:#fff;}
.dual-views{display:grid;grid-template-columns:1fr 1fr;flex:1;min-height:0;gap:1px;background:var(--border);}
.dual-views.single{grid-template-columns:1fr;}
.pane{position:relative;display:flex;flex-direction:column;background:#070c17;min-height:0;overflow:hidden;}
.pane-tag{position:absolute;top:7px;left:8px;font-size:10px;font-weight:700;padding:2px 7px;border-radius:6px;background:rgba(15,23,42,0.82);border:1px solid #334155;color:#cbd5e1;z-index:2;pointer-events:none;}
canvas.view-cv{width:100%;height:100%;display:block;flex:1;min-height:0;}
#vpCanvas{cursor:grab;}
#vpCanvas:active{cursor:grabbing;}
.hud{display:flex;align-items:center;justify-content:space-between;gap:6px;padding:6px 10px;background:#09101f;border-top:1px solid var(--border);font-size:11px;flex-wrap:wrap;}
.pills{display:flex;gap:6px;flex-wrap:wrap;}
.pill{background:#132038;border:1px solid #263a5c;border-radius:6px;padding:2px 7px;color:#cbd5e1;font-weight:600;font-size:10.5px;}
.pill.ok{background:#052e16;border-color:#15803d;color:#86efac;}
.inspector{display:flex;flex-direction:column;background:var(--panel);overflow-y:auto;padding:9px;gap:8px;min-height:0;}
.card{background:var(--card) !important;border:1px solid var(--border) !important;border-radius:9px;padding:9px;}
.card-title{font-size:11px;font-weight:800;color:#fb923c;text-transform:uppercase;letter-spacing:0.4px;margin-bottom:7px;display:flex;justify-content:space-between;align-items:center;}
.row{display:grid;grid-template-columns:1fr 1fr;gap:7px;margin-bottom:6px;}
.row3{display:grid;grid-template-columns:1fr 1fr 1fr;gap:6px;margin-bottom:6px;}
label.lbl{display:block;font-size:10.5px;color:var(--muted) !important;margin-bottom:3px;font-weight:600;}
select,input[type=number],input[type=text]{background:#0b1324 !important;color:#f1f5f9 !important;border:1px solid #2e4266 !important;border-radius:6px;padding:5px 7px;font-size:11.5px;width:100%;}
select option{background:#0b1324 !important;color:#f1f5f9 !important;}
input[type=color]{width:100%;height:26px;border:1px solid #2e4266;border-radius:6px;background:#0b1324;padding:2px;cursor:pointer;}
.chk{display:flex;align-items:center;gap:6px;font-size:11.5px;cursor:pointer;color:var(--fg) !important;}
.btn{border:0;border-radius:7px;padding:7px 10px;font-weight:700;font-size:11.5px;cursor:pointer;}
.btn-pri{background:linear-gradient(135deg,#f97316,#fbbf24);color:#271002;}
.btn-sec{background:#1b2944;color:var(--fg);border:1px solid #2d4268;}
.btn-sm{padding:4px 8px;font-size:11px;}
.footer{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:8px 12px;background:#0c1426;border-top:1px solid var(--border);flex-shrink:0;flex-wrap:wrap;}
.toast{position:fixed;bottom:56px;left:50%;transform:translateX(-50%);background:#052e16;border:1.5px solid #22c55e;color:#dcfce7;padding:9px 16px;border-radius:10px;font-size:12px;font-weight:700;box-shadow:0 10px 30px rgba(0,0,0,0.55);z-index:99;display:none;max-width:90vw;}
.toast.err{background:#450a0a;border-color:#ef4444;color:#fecaca;}
.tip{font-size:10.5px;color:#cbd5e1;background:#0c162b;border:1px solid #25385c;border-radius:6px;padding:6px 8px;line-height:1.35;}
@media(prefers-color-scheme:light){
  :root:not([data-theme="dark"]){color-scheme:light;--bg:#f8fafc;--panel:#ffffff;--card:#f1f5f9;--border:#cbd5e1;--fg:#0f172a;--muted:#475569;}
  html:not([data-theme="dark"]) .topbar,html:not([data-theme="dark"]) .footer,html:not([data-theme="dark"]) .hud{background:#ffffff !important;color:#0f172a !important;border-color:#cbd5e1 !important;}
  html:not([data-theme="dark"]) .brand h1{color:#0f172a !important;}
  html:not([data-theme="dark"]) .recipes{background:#f1f5f9 !important;border-color:#cbd5e1 !important;}
  html:not([data-theme="dark"]) .chip,html:not([data-theme="dark"]) .vbtn,html:not([data-theme="dark"]) .btn-sec,html:not([data-theme="dark"]) .pill{background:#ffffff !important;color:#1e293b !important;border-color:#cbd5e1 !important;}
  html:not([data-theme="dark"]) .chip:hover,html:not([data-theme="dark"]) .chip.active,html:not([data-theme="dark"]) .vbtn:hover,html:not([data-theme="dark"]) .vbtn.active{background:#ea580c !important;border-color:#c2410c !important;color:#ffffff !important;}
  html:not([data-theme="dark"]) .pill.ok{background:#dcfce7 !important;border-color:#4ade80 !important;color:#166534 !important;}
  html:not([data-theme="dark"]) .vp-bar{background:#f1f5f9 !important;border-color:#cbd5e1 !important;}
  html:not([data-theme="dark"]) .tip{background:#f1f5f9 !important;color:#334155 !important;border-color:#cbd5e1 !important;}
  html:not([data-theme="dark"]) input[type=number],html:not([data-theme="dark"]) input[type=text],html:not([data-theme="dark"]) select,html:not([data-theme="dark"]) select option{background:#ffffff !important;color:#0f172a !important;border-color:#cbd5e1 !important;}
}
:root[data-theme="light"]{color-scheme:light;--bg:#f8fafc;--panel:#ffffff;--card:#f1f5f9;--border:#cbd5e1;--fg:#0f172a;--muted:#475569;}
html[data-theme="light"] .topbar,html[data-theme="light"] .footer,html[data-theme="light"] .hud{background:#ffffff !important;color:#0f172a !important;border-color:#cbd5e1 !important;}
html[data-theme="light"] .brand h1{color:#0f172a !important;}
html[data-theme="light"] .recipes{background:#f1f5f9 !important;border-color:#cbd5e1 !important;}
html[data-theme="light"] .chip,html[data-theme="light"] .vbtn,html[data-theme="light"] .btn-sec,html[data-theme="light"] .pill{background:#ffffff !important;color:#1e293b !important;border-color:#cbd5e1 !important;}
html[data-theme="light"] .chip:hover,html[data-theme="light"] .chip.active,html[data-theme="light"] .vbtn:hover,html[data-theme="light"] .vbtn.active{background:#ea580c !important;border-color:#c2410c !important;color:#ffffff !important;}
html[data-theme="light"] .pill.ok{background:#dcfce7 !important;border-color:#4ade80 !important;color:#166534 !important;}
html[data-theme="light"] .vp-bar{background:#f1f5f9 !important;border-color:#cbd5e1 !important;}
html[data-theme="light"] .tip{background:#f1f5f9 !important;color:#334155 !important;border-color:#cbd5e1 !important;}
html[data-theme="light"] input[type=number],html[data-theme="light"] input[type=text],html[data-theme="light"] select,html[data-theme="light"] select option{background:#ffffff !important;color:#0f172a !important;border-color:#cbd5e1 !important;}
html[data-theme="dark"],html[data-theme="dark"] body{background:#080d18 !important;color:#e2e8f0 !important;}
html[data-theme="dark"] .topbar,html[data-theme="dark"] .footer{background:#0c1426 !important;color:#e2e8f0 !important;border-color:#243554 !important;}
html[data-theme="dark"] .inspector{background:#0f172a !important;color:#e2e8f0 !important;}
html[data-theme="dark"] .card{background:#142038 !important;border-color:#243554 !important;}
html[data-theme="dark"] select,html[data-theme="dark"] select option,html[data-theme="dark"] input[type=number],html[data-theme="dark"] input[type=text]{background:#0b1324 !important;color:#f1f5f9 !important;border-color:#2e4266 !important;}
</style></head><body>
<div class="app">
  <div class="topbar">
    <div class="brand">
      <h1>Anamorphic Shadow Studio</h1>
      <span class="badge">v__VER__ · Ray-Cast Optical</span>
    </div>
    <div style="display:flex;align-items:center;gap:6px;">
      <select id="matSel" style="width:auto;padding:3px 7px;font-size:11px;">
        <option value="PLA">PLA</option><option value="PETG">PETG</option><option value="ABS">ABS</option>
      </select>
      <button type="button" id="btnThemeAnam" class="vbtn" title="Theme: Auto / Light / Dark" style="padding:3px 8px;">◐</button>
      <select id="langSel" style="width:auto;padding:3px 7px;font-size:11px;">
        <option value="en">EN</option><option value="pt">PT</option><option value="es">ES</option>
        <option value="de">DE</option><option value="fr">FR</option><option value="zh">ZH</option><option value="ja">JA</option>
      </select>
    </div>
  </div>

  <div class="recipes">
    <span class="recipes-lbl" data-i18n="lbl_presets">1-Click Presets:</span>
    <button type="button" class="chip active" data-preset="dragon_tcg">Dragon TCG Card Frame</button>
    <button type="button" class="chip" data-preset="bat_photo">Bat Hero Photo Frame</button>
    <button type="button" class="chip" data-preset="moon_night">Star & Moon Nightlight</button>
    <button type="button" class="chip" data-preset="portrait_ams">Portrait AMS Projector</button>
    <button type="button" class="chip" data-preset="name_stencil">Name Stencil Projector</button>
  </div>

  <div class="main">
    <div class="stage">
      <div class="vp-bar">
        <div class="vp-btns">
          <button type="button" class="vbtn active" data-layout="dual" data-i18n="v_dual">Split View</button>
          <button type="button" class="vbtn" data-layout="shadow" data-i18n="v_shadow">Wall Shadow Sim</button>
          <button type="button" class="vbtn" data-layout="3d" data-i18n="v_3d">3D Model</button>
        </div>
        <div class="vp-btns">
          <button type="button" class="vbtn" data-cam="orbit">Orbit</button>
          <button type="button" class="vbtn" data-cam="top">Top</button>
          <button type="button" class="vbtn" data-cam="front">Front</button>
          <button type="button" class="vbtn" id="btnRefresh3d" data-i18n="btn_refresh">Refresh 3D</button>
        </div>
      </div>

      <div id="dualViews" class="dual-views">
        <div class="pane" id="paneShadow">
          <span class="pane-tag" id="shadowTag">Live Wall Shadow Simulator</span>
          <canvas id="shadowCanvas" class="view-cv"></canvas>
        </div>
        <div class="pane" id="pane3d">
          <span class="pane-tag">Watertight 3D Print Preview</span>
          <canvas id="vpCanvas" class="view-cv"></canvas>
        </div>
      </div>

      <div class="hud">
        <div class="pills">
          <span class="pill" id="hudDims">0 x 0 x 0 mm</span>
          <span class="pill" id="hudGrams">~0g PLA</span>
          <span class="pill" id="hudShadow">Wall: 46 x 42 cm</span>
          <span class="pill ok" id="hudManifold">0 Open Edges</span>
        </div>
        <span style="font-size:10.5px;color:var(--muted);" id="hudBridges">Auto-Bridges: 0</span>
      </div>
    </div>

    <div class="inspector">
      <div class="card">
        <div class="card-title"><span data-i18n="sec_mode">1. Projection Architecture</span></div>
        <label class="lbl" data-i18n="lbl_arch">Box / Frame Mode</label>
        <select id="modeSel" style="margin-bottom:7px;">
          <option value="wall_frame">Wall-Mounted Shadow Frame (4-Wall Ray-Cast)</option>
          <option value="projector_box">Tabletop Portrait / Stencil Projector Box</option>
        </select>

        <div id="wallOpts">
          <div class="row">
            <div>
              <label class="lbl">Center Insert Size</label>
              <select id="insertPreset">
                <option value="tcg">TCG Card (66 x 91 mm)</option>
                <option value="photo">Photo 10x15 (102 x 152 mm)</option>
                <option value="square">Square Emblem (80 x 80 mm)</option>
                <option value="custom">Custom Size</option>
              </select>
            </div>
            <div>
              <label class="lbl">Print Layout</label>
              <select id="flatPackSel">
                <option value="0">1-Piece Assembled Frame</option>
                <option value="1">Flat-Pack 5 Pieces (0 Supports)</option>
              </select>
            </div>
          </div>
          <div class="row3">
            <div><label class="lbl">Frame W</label><input type="number" id="inFW" value="72" step="1"></div>
            <div><label class="lbl">Frame H</label><input type="number" id="inFH" value="97" step="1"></div>
            <div><label class="lbl">Depth (mm)</label><input type="number" id="inFD" value="32" step="1"></div>
          </div>
          <div class="row3">
            <div><label class="lbl">LED Z (mm)</label><input type="number" id="inLedZ" value="40" step="1"></div>
            <div><label class="lbl">Wall Shadow W</label><input type="number" id="inSW" value="460" step="10"></div>
            <div><label class="lbl">Wall Shadow H</label><input type="number" id="inSH" value="420" step="10"></div>
          </div>
          <label class="chk"><input type="checkbox" id="chkLedArm" checked> <span>Include Central 5mm Point-LED Arm</span></label>
        </div>

        <div id="projOpts" style="display:none;">
          <div class="row">
            <div>
              <label class="lbl">Slide Mask Type</label>
              <select id="maskModeSel">
                <option value="ams_clear">2-Color AMS (Clear + Black Portrait)</option>
                <option value="stencil">1-Color Stencil Cutout + Auto-Bridges</option>
              </select>
            </div>
            <div>
              <label class="lbl">LED Mount Cradle</label>
              <select id="ledTypeSel">
                <option value="led_5mm">5mm Clear Point LED</option>
                <option value="cob_10mm">10mm COB Point LED</option>
                <option value="tealight">Tea Light Cradle (38mm)</option>
              </select>
            </div>
          </div>
          <div class="row3">
            <div><label class="lbl">Box W</label><input type="number" id="inPW" value="120" step="2"></div>
            <div><label class="lbl">Box H</label><input type="number" id="inPH" value="75" step="2"></div>
            <div><label class="lbl">Tilt (deg)</label><input type="number" id="inTilt" value="24" min="0" max="55" step="2"></div>
          </div>
          <div class="tip">Tip: Use a clear point-source LED (no frosted diffuser) for razor-sharp wall shadows. 2-Color AMS Clear+Black holds floating portrait details with zero bridges!</div>
        </div>
      </div>

      <div class="card">
        <div class="card-title"><span data-i18n="sec_art">2. Shadow Artwork (Image / Silhouette / Text)</span></div>
        <div style="display:flex;gap:4px;margin-bottom:7px;">
          <button type="button" class="chip art-tab active" data-art="builtin">Built-in Silhouettes</button>
          <button type="button" class="chip art-tab" data-art="upload">Upload PNG/JPG/SVG</button>
          <button type="button" class="chip art-tab" data-art="text">Custom Text</button>
        </div>

        <div id="artBuiltin">
          <select id="silSel">
            <option value="dragon">Winged Dragon (Charizard Style)</option>
            <option value="bat">Bat Hero Silhouette</option>
            <option value="cat_moon">Cat on Crescent Moon</option>
            <option value="stars_moon">Stars & Moon Nightlight</option>
            <option value="wolf">Howling Wolf Crest</option>
            <option value="portrait_demo">High-Contrast Portrait Demo</option>
          </select>
        </div>

        <div id="artUpload" style="display:none;">
          <div style="display:flex;gap:6px;align-items:center;margin-bottom:5px;">
            <button type="button" class="btn btn-sec btn-sm" id="btnUploadImg">Choose PNG / JPG / SVG</button>
            <input type="file" id="inImgFile" accept="image/png,image/jpeg,image/svg+xml,image/webp" style="display:none;">
            <label class="chk" style="margin-left:auto;"><input type="checkbox" id="chkInv"> <span>Invert</span></label>
          </div>
          <div style="display:flex;align-items:center;gap:6px;">
            <span style="font-size:10.5px;color:var(--muted);">Contrast</span>
            <input type="range" id="inThr" min="25" max="230" value="128" style="flex:1;">
          </div>
        </div>

        <div id="artText" style="display:none;">
          <label class="lbl">Projected Text (Full Accents Supported)</label>
          <input type="text" id="inTxt" value="SEVENLABS" maxlength="18">
        </div>
      </div>

      <div class="card">
        <div class="card-title"><span data-i18n="sec_eng">3. Print Engineering & Colors</span></div>
        <div class="row3">
          <div><label class="lbl">Wall (mm)</label><input type="number" id="inWall" value="2.4" step="0.2" min="1.6" max="4.0"></div>
          <div><label class="lbl">Bridge (mm)</label><input type="number" id="inBridge" value="1.6" step="0.2" min="1.0" max="3.5"></div>
          <div><label class="lbl">Frame Color</label><input type="color" id="inBaseCol" value="#EF4444"></div>
        </div>
        <label class="chk"><input type="checkbox" id="chkSupportFree" checked> <span>Support-Free Solid Walls (Zero Floating Regions)</span></label>
          <label class="chk"><input type="checkbox" id="chkBridges" checked> <span>Auto-Bridge Floating Islands (Shapely)</span></label>
      </div>
    </div>
  </div>

  <div class="footer">
    <div style="display:flex;gap:6px;flex-wrap:wrap;">
      <button type="button" class="btn btn-pri" id="btn3mf" data-i18n="btn_3mf">Export .3MF</button>
      <button type="button" class="btn btn-sec" id="btnStl" data-i18n="btn_stl">Export .STL</button>
    </div>
    <span style="font-size:11px;color:var(--muted);" id="footStatus">Ready · Exact Ray-Cast Optical Geometry</span>
  </div>
</div>

<div id="toastBox" class="toast"></div>

<script>
const I18N = {
  en:{lbl_presets:"1-Click Presets:",v_dual:"Split View",v_shadow:"Wall Shadow Sim",v_3d:"3D Model",btn_refresh:"Refresh 3D",sec_mode:"1. Projection Architecture",lbl_arch:"Box / Frame Mode",sec_art:"2. Shadow Artwork (Image / Silhouette / Text)",sec_eng:"3. Print Engineering & Colors",btn_3mf:"Export .3MF",btn_stl:"Export .STL"},
  pt:{lbl_presets:"Presets 1-Clique:",v_dual:"Tela Dividida",v_shadow:"Simulador de Sombra",v_3d:"Modelo 3D",btn_refresh:"Atualizar 3D",sec_mode:"1. Arquitetura de Projeção",lbl_arch:"Modo da Caixa / Moldura",sec_art:"2. Arte da Sombra (Imagem / Silhueta / Texto)",sec_eng:"3. Engenharia de Impressão e Cores",btn_3mf:"Exportar .3MF",btn_stl:"Exportar .STL"},
  es:{lbl_presets:"Presets 1-Clic:",v_dual:"Vista Dividida",v_shadow:"Simulador de Sombra",v_3d:"Modelo 3D",btn_refresh:"Actualizar 3D",sec_mode:"1. Arquitectura de Proyección",lbl_arch:"Modo de Caja / Marco",sec_art:"2. Arte de Sombra (Imagen / Silueta / Texto)",sec_eng:"3. Ingeniería y Colores",btn_3mf:"Exportar .3MF",btn_stl:"Exportar .STL"},
  de:{lbl_presets:"1-Klick-Presets:",v_dual:"Geteilte Ansicht",v_shadow:"Schatten-Simulator",v_3d:"3D-Modell",btn_refresh:"3D aktualisieren",sec_mode:"1. Projektions-Architektur",lbl_arch:"Box- / Rahmen-Modus",sec_art:"2. Schatten-Motiv (Bild / Silhouette / Text)",sec_eng:"3. Druck-Parameter & Farben",btn_3mf:".3MF exportieren",btn_stl:".STL exportieren"},
  fr:{lbl_presets:"Préréglages 1-Clic:",v_dual:"Vue Partagée",v_shadow:"Simulateur d'Ombre",v_3d:"Modèle 3D",btn_refresh:"Actualiser 3D",sec_mode:"1. Architecture de Projection",lbl_arch:"Mode Boîte / Cadre",sec_art:"2. Visuel d'Ombre (Image / Silhouette / Texte)",sec_eng:"3. Ingénierie & Couleurs",btn_3mf:"Exporter .3MF",btn_stl:"Exporter .STL"},
  zh:{lbl_presets:"一键预设:",v_dual:"分屏视图",v_shadow:"墙面阴影模拟",v_3d:"3D 模型",btn_refresh:"刷新 3D",sec_mode:"1. 投影结构模式",lbl_arch:"盒体 / 画框模式",sec_art:"2. 阴影图案 (图片 / 剪影 / 文字)",sec_eng:"3. 打印工程与颜色",btn_3mf:"导出 .3MF",btn_stl:"导出 .STL"},
  ja:{lbl_presets:"1クリックプリセット:",v_dual:"分割表示",v_shadow:"壁面影シミュレーター",v_3d:"3Dモデル",btn_refresh:"3D更新",sec_mode:"1. 投影構造モード",lbl_arch:"ボックス / フレーム",sec_art:"2. 影アート (画像 / シルエット / 文字)",sec_eng:"3. 印刷設定・カラー",btn_3mf:".3MF 出力",btn_stl:".STL 出力"}
};

let artSource = "builtin";
let uploadedImg = null;
let lastMaskObj = null;
let mesh3D = null;
let cam = {yaw: 0.62, pitch: 0.48, zoom: 1.0, dragging: false, lx: 0, ly: 0};
let prevTimer = null;
let toastTimer = null;

function sendMsg(o){ if (window.orca && typeof window.orca.postMessage === "function") window.orca.postMessage(JSON.stringify(o)); }
function showToast(msg, isErr){
  const t = document.getElementById("toastBox");
  t.className = "toast" + (isErr ? " err" : "");
  t.textContent = msg; t.style.display = "block";
  document.getElementById("footStatus").textContent = msg;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => { t.style.display = "none"; }, isErr ? 5500 : 4200);
}
function applyLang(lc){ const d = I18N[lc] || I18N.en; document.querySelectorAll("[data-i18n]").forEach(el => { const k = el.getAttribute("data-i18n"); if (d[k]) el.textContent = d[k]; }); }
function hexToRgb(hex){ const h = (hex || "#EF4444").replace("#",""); const n = parseInt(h.slice(0,6),16) || 0xef4444; return [(n>>16)&255,(n>>8)&255,n&255]; }

function drawBuiltinSilhouette(ctx, kind, W, H){
  ctx.fillStyle = "#FFFFFF";
  ctx.save();
  ctx.translate(W * 0.5, H * 0.5);
  const s = Math.min(W, H) * 0.44;
  if (kind === "dragon") {
    // Iconic winged dragon silhouette (Charizard-like outline!)
    ctx.beginPath();
    ctx.moveTo(0, -s * 0.92); // head/horn
    ctx.lineTo(s * 0.22, -s * 0.80); ctx.lineTo(s * 0.08, -s * 0.65); ctx.lineTo(s * 0.14, -s * 0.30);
    // Right wing
    ctx.lineTo(s * 0.62, -s * 0.95); ctx.lineTo(s * 1.02, -s * 0.32); ctx.lineTo(s * 0.84, s * 0.16);
    ctx.lineTo(s * 0.56, -s * 0.02); ctx.lineTo(s * 0.44, s * 0.12);
    // Right arm + leg + tail
    ctx.lineTo(s * 0.72, s * 0.28); ctx.lineTo(s * 0.64, s * 0.42); ctx.lineTo(s * 0.36, s * 0.32);
    ctx.lineTo(s * 0.58, s * 0.64); ctx.lineTo(s * 0.94, s * 0.78); ctx.lineTo(s * 0.62, s * 0.92);
    ctx.lineTo(s * 0.18, s * 0.84); ctx.lineTo(0, s * 0.72);
    // Left leg + arm
    ctx.lineTo(-s * 0.46, s * 0.88); ctx.lineTo(-s * 0.76, s * 0.62); ctx.lineTo(-s * 0.42, s * 0.34);
    ctx.lineTo(-s * 0.74, s * 0.36); ctx.lineTo(-s * 0.68, s * 0.18); ctx.lineTo(-s * 0.44, s * 0.08);
    // Left wing
    ctx.lineTo(-s * 0.98, s * 0.05); ctx.lineTo(-s * 1.02, -s * 0.46); ctx.lineTo(-s * 0.58, -s * 0.92);
    ctx.lineTo(-s * 0.16, -s * 0.32); ctx.lineTo(-s * 0.14, -s * 0.68); ctx.lineTo(-s * 0.32, -s * 0.76);
    ctx.closePath(); ctx.fill();
  } else if (kind === "bat") {
    ctx.beginPath();
    ctx.moveTo(0, -s * 0.45);
    ctx.lineTo(s * 0.12, -s * 0.62); ctx.lineTo(s * 0.18, -s * 0.32);
    ctx.quadraticCurveTo(s * 0.55, -s * 0.68, s * 1.02, -s * 0.25);
    ctx.quadraticCurveTo(s * 0.78, s * 0.15, s * 0.64, s * 0.35);
    ctx.quadraticCurveTo(s * 0.42, s * 0.05, s * 0.26, s * 0.35);
    ctx.lineTo(0, s * 0.62);
    ctx.lineTo(-s * 0.26, s * 0.35);
    ctx.quadraticCurveTo(-s * 0.42, s * 0.05, -s * 0.64, s * 0.35);
    ctx.quadraticCurveTo(-s * 0.78, s * 0.15, -s * 1.02, -s * 0.25);
    ctx.quadraticCurveTo(-s * 0.55, -s * 0.68, -s * 0.18, -s * 0.32);
    ctx.lineTo(-s * 0.12, -s * 0.62);
    ctx.closePath(); ctx.fill();
  } else if (kind === "cat_moon") {
    ctx.beginPath(); ctx.arc(0, 0, s * 0.88, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = "#000000";
    ctx.beginPath(); ctx.arc(s * 0.28, -s * 0.12, s * 0.68, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = "#FFFFFF";
    ctx.beginPath(); ctx.ellipse(-s * 0.15, s * 0.48, s * 0.22, s * 0.30, 0, 0, Math.PI * 2); ctx.fill();
    ctx.beginPath(); ctx.arc(-s * 0.12, s * 0.14, s * 0.18, 0, Math.PI * 2); ctx.fill();
    ctx.beginPath(); ctx.moveTo(-s*0.26, s*0.04); ctx.lineTo(-s*0.22, -s*0.14); ctx.lineTo(-s*0.10, s*0.02); ctx.fill();
    ctx.beginPath(); ctx.moveTo(s*0.02, s*0.04); ctx.lineTo(-s*0.02, -s*0.14); ctx.lineTo(-s*0.12, s*0.02); ctx.fill();
  } else if (kind === "stars_moon") {
    ctx.beginPath(); ctx.arc(-s * 0.18, 0, s * 0.75, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = "#000000";
    ctx.beginPath(); ctx.arc(s * 0.12, -s * 0.12, s * 0.58, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = "#FFFFFF";
    const stars = [[s*0.58, -s*0.48, s*0.24], [s*0.74, s*0.15, s*0.18], [s*0.42, s*0.62, s*0.20]];
    stars.forEach(([sx, sy, sr]) => {
      ctx.beginPath();
      for (let i = 0; i < 10; i++) {
        const a = -Math.PI/2 + i * Math.PI/5;
        const r = i % 2 === 0 ? sr : sr * 0.42;
        if (i === 0) ctx.moveTo(sx + Math.cos(a)*r, sy + Math.sin(a)*r);
        else ctx.lineTo(sx + Math.cos(a)*r, sy + Math.sin(a)*r);
      }
      ctx.closePath(); ctx.fill();
    });
  } else if (kind === "wolf") {
    ctx.beginPath();
    ctx.moveTo(-s*0.65, s*0.85); ctx.lineTo(-s*0.58, s*0.15); ctx.lineTo(-s*0.25, -s*0.35);
    ctx.lineTo(-s*0.18, -s*0.78); ctx.lineTo(0, -s*0.56); ctx.lineTo(s*0.18, -s*0.88);
    ctx.lineTo(s*0.46, -s*0.92); ctx.lineTo(s*0.54, -s*0.72); ctx.lineTo(s*0.28, -s*0.42);
    ctx.lineTo(s*0.42, s*0.12); ctx.lineTo(s*0.68, s*0.85);
    ctx.closePath(); ctx.fill();
  } else {
    // High-contrast stylized portrait demo (helmet + face + shoulders!)
    ctx.beginPath(); ctx.arc(0, -s*0.22, s*0.48, Math.PI, 0); ctx.lineTo(s*0.46, s*0.12); ctx.lineTo(-s*0.46, s*0.12); ctx.closePath(); ctx.fill();
    ctx.fillStyle = "#000000";
    ctx.beginPath(); ctx.ellipse(0, -s*0.12, s*0.34, s*0.36, 0, 0, Math.PI*2); ctx.fill();
    ctx.fillStyle = "#FFFFFF";
    // Eyes, nose, beard, jersey shoulders
    ctx.fillRect(-s*0.22, -s*0.22, s*0.14, s*0.07);
    ctx.fillRect(s*0.08, -s*0.22, s*0.14, s*0.07);
    ctx.beginPath(); ctx.arc(0, s*0.04, s*0.26, 0.15, Math.PI - 0.15); ctx.lineWidth = s*0.14; ctx.strokeStyle = "#FFFFFF"; ctx.stroke();
    ctx.beginPath(); ctx.moveTo(-s*0.92, s*0.92); ctx.quadraticCurveTo(0, s*0.25, s*0.92, s*0.92); ctx.closePath(); ctx.fill();
  }
  ctx.restore();
}

function buildArtworkMask(){
  const mw = 160, mh = 160;
  const off = document.createElement("canvas");
  off.width = mw; off.height = mh;
  const ctx = off.getContext("2d");
  ctx.fillStyle = "#000000";
  ctx.fillRect(0, 0, mw, mh);

  if (artSource === "builtin") {
    drawBuiltinSilhouette(ctx, document.getElementById("silSel").value, mw, mh);
  } else if (artSource === "text") {
    const txt = (document.getElementById("inTxt").value || "ORCA").trim() || "ORCA";
    ctx.fillStyle = "#FFFFFF";
    ctx.font = "900 34px system-ui, -apple-system, Segoe UI, sans-serif";
    ctx.textAlign = "center"; ctx.textBaseline = "middle";
    ctx.fillText(txt, mw / 2, mh / 2, mw - 14);
  } else if (artSource === "upload" && uploadedImg) {
    const thr = parseInt(document.getElementById("inThr").value || "128", 10);
    const inv = document.getElementById("chkInv").checked;
    const sc = Math.min((mw - 10) / uploadedImg.width, (mh - 10) / uploadedImg.height);
    const dw = uploadedImg.width * sc, dh = uploadedImg.height * sc;
    ctx.fillStyle = inv ? "#000000" : "#FFFFFF";
    ctx.fillRect(0, 0, mw, mh);
    ctx.drawImage(uploadedImg, (mw - dw) / 2, (mh - dh) / 2, dw, dh);
    const id = ctx.getImageData(0, 0, mw, mh);
    const d = id.data;
    const bytes = new Uint8Array(mw * mh);
    for (let i = 0; i < mw * mh; i++) {
      const a = d[i * 4 + 3];
      const lum = 0.299 * d[i * 4] + 0.587 * d[i * 4 + 1] + 0.114 * d[i * 4 + 2];
      let on = a < 40 ? false : (lum < thr);
      if (inv) on = !on;
      bytes[i] = on ? 255 : 0;
    }
    let bin = "";
    for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    lastMaskObj = {w: mw, h: mh, b64: btoa(bin), raw: bytes};
    drawWallShadowSim();
    return lastMaskObj;
  }

  const d = ctx.getImageData(0, 0, mw, mh).data;
  const bytes = new Uint8Array(mw * mh);
  for (let i = 0; i < mw * mh; i++) bytes[i] = d[i * 4] > 110 ? 255 : 0;
  let bin = "";
  for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
  lastMaskObj = {w: mw, h: mh, b64: btoa(bin), raw: bytes};
  drawWallShadowSim();
  return lastMaskObj;
}

function drawWallShadowSim(){
  const cv = document.getElementById("shadowCanvas");
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  const W = cv.clientWidth || 360, H = cv.clientHeight || 320;
  if (cv.width !== Math.round(W * dpr) || cv.height !== Math.round(H * dpr)) {
    cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
  }
  const ctx = cv.getContext("2d");
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  const mode = document.getElementById("modeSel").value;

  // Room wall radial LED glow background
  const cx = W * 0.5, cy = (mode === "wall_frame") ? H * 0.5 : H * 0.44;
  const g = ctx.createRadialGradient(cx, cy, 8, cx, cy, Math.max(W, H) * 0.65);
  if (mode === "wall_frame") {
    g.addColorStop(0, "#ffb36b"); g.addColorStop(0.28, "#7c2d12"); g.addColorStop(0.70, "#1e293b"); g.addColorStop(1, "#05070d");
  } else {
    g.addColorStop(0, "#f8fafc"); g.addColorStop(0.48, "#cbd5e1"); g.addColorStop(0.85, "#475569"); g.addColorStop(1, "#0f172a");
  }
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, W, H);

  if (lastMaskObj && lastMaskObj.raw) {
    const mw = lastMaskObj.w, mh = lastMaskObj.h, raw = lastMaskObj.raw;
    const off = document.createElement("canvas");
    off.width = mw; off.height = mh;
    const octx = off.getContext("2d");
    const img = octx.createImageData(mw, mh);
    for (let i = 0; i < mw * mh; i++) {
      if (raw[i] > 127) {
        img.data[i*4] = 8; img.data[i*4+1] = 10; img.data[i*4+2] = 15; img.data[i*4+3] = 232;
      }
    }
    octx.putImageData(img, 0, 0);
    const sz = Math.min(W, H) * 0.80;
    ctx.save();
    ctx.filter = "blur(1.2px)";
    ctx.drawImage(off, cx - sz * 0.5, cy - sz * 0.5, sz, sz);
    ctx.restore();
  }

  // Draw glowing frame box in center (Mode 1) or projector box at bottom (Mode 2)
  const col = document.getElementById("inBaseCol").value || "#EF4444";
  if (mode === "wall_frame") {
    const fw = parseFloat(document.getElementById("inFW").value) || 72;
    const fh = parseFloat(document.getElementById("inFH").value) || 97;
    const sw = parseFloat(document.getElementById("inSW").value) || 460;
    const sh = parseFloat(document.getElementById("inSH").value) || 420;
    const sz = Math.min(W, H) * 0.80;
    const bw = Math.max(26, sz * (fw / sw));
    const bh = Math.max(32, sz * (fh / sh));
    ctx.fillStyle = col;
    ctx.fillRect(cx - bw/2, cy - bh/2, bw, bh);
    ctx.fillStyle = "#fb923c";
    ctx.fillRect(cx - bw/2 + 4, cy - bh/2 + 4, bw - 8, bh - 8);
    // Point LED dot
    ctx.fillStyle = "#ffffff";
    ctx.beginPath(); ctx.arc(cx, cy, 4.5, 0, Math.PI * 2); ctx.fill();
  } else {
    const bw = Math.min(W * 0.55, 190), bh = 36;
    ctx.fillStyle = col;
    ctx.fillRect(cx - bw/2, H - bh - 12, bw, bh);
    ctx.strokeStyle = "#475569";
    ctx.strokeRect(cx - bw/2, H - bh - 12, bw, bh);
  }
}

function draw3D(){
  const cv = document.getElementById("vpCanvas");
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  const w = cv.clientWidth || 360, h = cv.clientHeight || 320;
  if (cv.width !== Math.round(w * dpr) || cv.height !== Math.round(h * dpr)) {
    cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr);
  }
  const ctx = cv.getContext("2d");
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.clearRect(0, 0, w, h);
  if (!mesh3D || !mesh3D.parts || !mesh3D.parts.length) {
    ctx.fillStyle = "#64748b"; ctx.font = "600 12px system-ui"; ctx.textAlign = "center";
    ctx.fillText("Ray-casting 3D geometry...", w / 2, h / 2);
    return;
  }
  const b = mesh3D.bounds;
  const cx = (b[0]+b[3])*0.5, cy = (b[1]+b[4])*0.5, cz = (b[2]+b[5])*0.5;
  const span = Math.max(25, Math.hypot(b[3]-b[0], b[4]-b[1], b[5]-b[2]));
  const scale = (Math.min(w, h) * 0.72 / span) * cam.zoom;
  const cyaw = Math.cos(cam.yaw), syaw = Math.sin(cam.yaw);
  const cp = Math.cos(cam.pitch), sp = Math.sin(cam.pitch);
  function proj(x, y, z){
    const dx = x - cx, dy = y - cy, dz = z - cz;
    const x1 = dx * cyaw - dy * syaw, y1 = dx * syaw + dy * cyaw;
    return [w*0.5 + x1*scale, h*0.52 - (y1*sp + dz*cp)*scale, y1*cp - dz*sp];
  }
  // PEI Z=0 grid
  const gh = Math.max(50, Math.ceil(span * 0.7 / 10) * 10);
  ctx.strokeStyle = "rgba(251,146,60,0.14)"; ctx.lineWidth = 1; ctx.beginPath();
  for (let g = -gh; g <= gh; g += 15) {
    const a = proj(cx+g, cy-gh, 0), c = proj(cx+g, cy+gh, 0);
    ctx.moveTo(a[0], a[1]); ctx.lineTo(c[0], c[1]);
    const d = proj(cx-gh, cy+g, 0), e = proj(cx+gh, cy+g, 0);
    ctx.moveTo(d[0], d[1]); ctx.lineTo(e[0], e[1]);
  }
  ctx.stroke();

  const drawList = [];
  const lx = 0.42, ly = -0.55, lz = 0.72;
  for (const part of mesh3D.parts) {
    const rgb = hexToRgb(part.color);
    const pv = part.verts.map(v => proj(v[0], v[1], v[2]));
    for (const tri of part.tris) {
      const p0 = pv[tri[0]], p1 = pv[tri[1]], p2 = pv[tri[2]];
      if (!p0 || !p1 || !p2) continue;
      const area = (p1[0]-p0[0])*(p2[1]-p0[1]) - (p1[1]-p0[1])*(p2[0]-p0[0]);
      if (area > 0) continue;
      const v0 = part.verts[tri[0]], v1 = part.verts[tri[1]], v2 = part.verts[tri[2]];
      const ux = v1[0]-v0[0], uy = v1[1]-v0[1], uz = v1[2]-v0[2];
      const wx = v2[0]-v0[0], wy = v2[1]-v0[1], wz = v2[2]-v0[2];
      let nx = uy*wz - uz*wy, ny = uz*wx - ux*wz, nz = ux*wy - uy*wx;
      const nl = Math.hypot(nx, ny, nz) || 1;
      const shade = 0.30 + 0.70 * Math.max(0, (nx*lx + ny*ly + nz*lz) / nl);
      drawList.push({p0, p1, p2, depth: (p0[2]+p1[2]+p2[2])/3, rgb, shade});
    }
  }
  drawList.sort((a, b) => b.depth - a.depth);
  for (const f of drawList) {
    ctx.fillStyle = `rgb(${Math.round(f.rgb[0]*f.shade)},${Math.round(f.rgb[1]*f.shade)},${Math.round(f.rgb[2]*f.shade)})`;
    ctx.beginPath(); ctx.moveTo(f.p0[0], f.p0[1]); ctx.lineTo(f.p1[0], f.p1[1]); ctx.lineTo(f.p2[0], f.p2[1]); ctx.closePath(); ctx.fill();
  }
}

function currentSpec(){
  const m = buildArtworkMask();
  const mode = document.getElementById("modeSel").value;
  return {
    mode,
    frame_w: parseFloat(document.getElementById(mode === "wall_frame" ? "inFW" : "inPW").value) || 72,
    frame_h: parseFloat(document.getElementById(mode === "wall_frame" ? "inFH" : "inPH").value) || 97,
    box_depth: parseFloat(document.getElementById("inFD").value) || 32,
    led_z: parseFloat(document.getElementById("inLedZ").value) || 40,
    shadow_w: parseFloat(document.getElementById("inSW").value) || 460,
    shadow_h: parseFloat(document.getElementById("inSH").value) || 420,
    led_arm: document.getElementById("chkLedArm").checked,
    flat_pack: document.getElementById("flatPackSel").value === "1",
    mask_mode: document.getElementById("maskModeSel").value,
    led_type: document.getElementById("ledTypeSel").value,
    tilt_deg: (() => { const v = parseFloat(document.getElementById("inTilt").value); return Number.isFinite(v) ? v : 0; })(),
    wall_mm: parseFloat(document.getElementById("inWall").value) || 2.4,
    bridge_mm: parseFloat(document.getElementById("inBridge").value) || 1.6,
    support_free_walls: document.getElementById("chkSupportFree").checked,
    auto_bridges: document.getElementById("chkBridges").checked,
    base_color: document.getElementById("inBaseCol").value || "#EF4444",
    material: document.getElementById("matSel").value || "PLA",
    mask: m ? {w: m.w, h: m.h, b64: m.b64} : null,
  };
}

function schedulePreview(){
  buildArtworkMask();
  clearTimeout(prevTimer);
  prevTimer = setTimeout(() => {
    const s = currentSpec();
    s.action = "preview_3d";
    sendMsg(s);
  }, 180);
}

function onHostMessage(raw){
  let d = raw; if (typeof raw === "string") { try { d = JSON.parse(raw); } catch(e){ return; } }
  if (!d) return;
  if (d.type === "preview_ready" && d.ok) {
    mesh3D = d;
    document.getElementById("hudDims").textContent = d.dims_mm[0] + " x " + d.dims_mm[1] + " x " + d.dims_mm[2] + " mm";
    document.getElementById("hudGrams").textContent = "~" + d.grams + "g " + d.material + (d.colors > 1 ? " · " + d.colors + " colors" : "");
    document.getElementById("hudShadow").textContent = "Wall: " + d.wall_shadow_cm[0] + " x " + d.wall_shadow_cm[1] + " cm";
    document.getElementById("hudManifold").textContent = d.open_edges + " Open Edges · " + d.tris.toLocaleString() + " tris";
    document.getElementById("hudBridges").textContent = "Auto-Bridges: " + (d.bridges || 0);
    draw3D();
  } else if (d.type === "export_ready" && d.ok) {
    const bin = atob(d.b64); const bytes = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
    const url = URL.createObjectURL(new Blob([bytes], {type: d.mime}));
    const a = document.createElement("a"); a.href = url; a.download = d.filename;
    document.body.appendChild(a); a.click(); document.body.removeChild(a);
    setTimeout(() => URL.revokeObjectURL(url), 4000);
    const m = d.meta || {};
    showToast("Exported " + d.filename + " (" + (m.tris||0).toLocaleString() + " tris · " + (m.open_edges||0) + " open edges · " + d.elapsed_ms + " ms)", false);
  } else if (d.type === "error") {
    showToast("Error: " + d.message, true);
  }
}
if (window.orca && typeof window.orca.onMessage === "function") window.orca.onMessage(onHostMessage);
window.__orca_on_message = onHostMessage;

// Wiring
const vp = document.getElementById("vpCanvas");
vp.onmousedown = e => { cam.dragging = true; cam.lx = e.clientX; cam.ly = e.clientY; };
window.addEventListener("mouseup", () => { cam.dragging = false; });
window.addEventListener("mousemove", e => {
  if (!cam.dragging) return;
  cam.yaw += (e.clientX - cam.lx) * 0.01;
  cam.pitch = Math.max(-1.45, Math.min(1.45, cam.pitch + (e.clientY - cam.ly) * 0.01));
  cam.lx = e.clientX; cam.ly = e.clientY; draw3D();
});
vp.addEventListener("wheel", e => { e.preventDefault(); cam.zoom = Math.max(0.35, Math.min(3.5, cam.zoom * (e.deltaY > 0 ? 0.9 : 1.1))); draw3D(); }, {passive: false});
window.addEventListener("resize", () => { drawWallShadowSim(); draw3D(); });

document.querySelectorAll("[data-layout]").forEach(btn => {
  btn.onclick = () => {
    document.querySelectorAll("[data-layout]").forEach(b => b.classList.remove("active"));
    btn.classList.add("active");
    const l = btn.getAttribute("data-layout");
    const dv = document.getElementById("dualViews");
    document.getElementById("paneShadow").style.display = (l === "3d") ? "none" : "flex";
    document.getElementById("pane3d").style.display = (l === "shadow") ? "none" : "flex";
    dv.classList.toggle("single", l !== "dual");
    setTimeout(() => { drawWallShadowSim(); draw3D(); }, 30);
  };
});
document.querySelectorAll("[data-cam]").forEach(btn => {
  btn.onclick = () => {
    const m = btn.getAttribute("data-cam");
    if (m === "top") { cam.yaw = 0; cam.pitch = 1.48; }
    else if (m === "front") { cam.yaw = 0; cam.pitch = 0.05; }
    else { cam.yaw = 0.62; cam.pitch = 0.48; }
    cam.zoom = 1.0; draw3D();
  };
});

document.getElementById("modeSel").onchange = () => {
  const w = document.getElementById("modeSel").value === "wall_frame";
  document.getElementById("wallOpts").style.display = w ? "block" : "none";
  document.getElementById("projOpts").style.display = w ? "none" : "block";
  schedulePreview();
};
document.getElementById("insertPreset").onchange = () => {
  const v = document.getElementById("insertPreset").value;
  if (v === "tcg") { document.getElementById("inFW").value = 72; document.getElementById("inFH").value = 97; }
  else if (v === "photo") { document.getElementById("inFW").value = 108; document.getElementById("inFH").value = 158; }
  else if (v === "square") { document.getElementById("inFW").value = 86; document.getElementById("inFH").value = 86; }
  schedulePreview();
};

function setArtSource(src){
  artSource = src;
  document.querySelectorAll(".art-tab").forEach(b => b.classList.toggle("active", b.getAttribute("data-art") === src));
  document.getElementById("artBuiltin").style.display = (src === "builtin") ? "block" : "none";
  document.getElementById("artUpload").style.display = (src === "upload") ? "block" : "none";
  document.getElementById("artText").style.display = (src === "text") ? "block" : "none";
  schedulePreview();
}
document.querySelectorAll(".art-tab").forEach(b => b.onclick = () => setArtSource(b.getAttribute("data-art")));
document.getElementById("btnUploadImg").onclick = () => document.getElementById("inImgFile").click();
document.getElementById("inImgFile").onchange = e => {
  const f = e.target.files && e.target.files[0]; if (!f) return;
  const u = URL.createObjectURL(f); const im = new Image();
  im.onload = () => { uploadedImg = im; URL.revokeObjectURL(u); schedulePreview(); showToast("Loaded shadow image: " + f.name, false); };
  im.src = u;
};

document.querySelectorAll("[data-preset]").forEach(btn => {
  btn.onclick = () => {
    document.querySelectorAll("[data-preset]").forEach(b => b.classList.remove("active"));
    btn.classList.add("active");
    const p = btn.getAttribute("data-preset");
    if (p === "dragon_tcg") {
      document.getElementById("modeSel").value = "wall_frame"; document.getElementById("insertPreset").value = "tcg";
      document.getElementById("inFW").value = 72; document.getElementById("inFH").value = 97; document.getElementById("inBaseCol").value = "#EF4444";
      document.getElementById("silSel").value = "dragon"; setArtSource("builtin");
    } else if (p === "bat_photo") {
      document.getElementById("modeSel").value = "wall_frame"; document.getElementById("insertPreset").value = "photo";
      document.getElementById("inFW").value = 108; document.getElementById("inFH").value = 158; document.getElementById("inBaseCol").value = "#1E293B";
      document.getElementById("silSel").value = "bat"; setArtSource("builtin");
    } else if (p === "moon_night") {
      document.getElementById("modeSel").value = "wall_frame"; document.getElementById("insertPreset").value = "square";
      document.getElementById("inFW").value = 86; document.getElementById("inFH").value = 86; document.getElementById("inBaseCol").value = "#3B82F6";
      document.getElementById("silSel").value = "stars_moon"; setArtSource("builtin");
    } else if (p === "portrait_ams") {
      document.getElementById("modeSel").value = "projector_box"; document.getElementById("maskModeSel").value = "ams_clear";
      document.getElementById("inBaseCol").value = "#1E293B"; document.getElementById("silSel").value = "portrait_demo"; setArtSource("builtin");
    } else if (p === "name_stencil") {
      document.getElementById("modeSel").value = "projector_box"; document.getElementById("maskModeSel").value = "stencil";
      document.getElementById("inBaseCol").value = "#0F172A"; document.getElementById("inTxt").value = "SEVENLABS"; setArtSource("text");
    }
    document.getElementById("modeSel").onchange();
  };
});

["flatPackSel","inFW","inFH","inFD","inLedZ","inSW","inSH","chkLedArm","maskModeSel","ledTypeSel","inPW","inPH","inTilt","silSel","inThr","chkInv","inTxt","inWall","inBridge","inBaseCol","chkSupportFree", "chkBridges","matSel"].forEach(id => {
  const el = document.getElementById(id);
  el.addEventListener("change", schedulePreview);
  if (el.tagName === "INPUT" && (el.type === "range" || el.type === "text" || el.type === "number")) el.addEventListener("input", schedulePreview);
});
document.getElementById("btnRefresh3d").onclick = schedulePreview;
document.getElementById("btn3mf").onclick = () => { const s = currentSpec(); s.action = "export"; s.format = "3mf"; sendMsg(s); };
document.getElementById("btnStl").onclick = () => { const s = currentSpec(); s.action = "export"; s.format = "stl"; sendMsg(s); };

const ls = document.getElementById("langSel");
ls.value = "__INIT_LANG__"; applyLang(ls.value);
ls.onchange = () => applyLang(ls.value);
schedulePreview();

(function(){
  const btn = document.getElementById("btnThemeAnam");
  if (!btn) return;
  const apply = (mode) => {
    if (mode === "light" || mode === "dark") {
      document.documentElement.setAttribute("data-theme", mode);
      btn.textContent = mode === "dark" ? "☾" : "☀";
      btn.title = "Theme: " + mode;
    } else {
      document.documentElement.removeAttribute("data-theme");
      btn.textContent = "◐";
      btn.title = "Theme: Auto";
    }
    try { localStorage.setItem("orca_anam_theme", mode || "auto"); } catch (_) {}
  };
  let saved = "auto";
  try { saved = localStorage.getItem("orca_anam_theme") || "auto"; } catch (_) {}
  apply(saved);
  btn.addEventListener("click", () => {
    const cur = document.documentElement.getAttribute("data-theme") || "auto";
    apply(cur === "auto" ? "dark" : (cur === "dark" ? "light" : "auto"));
  });
})();

</script></body></html>"""


_CONTROLLER = AnamorphicShadowController()
_DOCK_HANDLE: Any = None


def get_html() -> str:
    return PANEL_HTML.replace("__VER__", PLUGIN_VERSION).replace("__INIT_LANG__", detect_host_lang())


def get_ui() -> str:
    return get_html()


def _open_or_show_dock() -> Any:
    global _DOCK_HANDLE
    if _DOCK_HANDLE is not None:
        try:
            _DOCK_HANDLE.show()
            return _DOCK_HANDLE
        except Exception:
            _DOCK_HANDLE = None
    ui = getattr(orca, "ui", None) if orca else None
    if ui is None or not hasattr(ui, "create_dock_panel"):
        return None

    def _on_msg(raw: Any) -> None:
        post_fn = (
            (lambda m: _DOCK_HANDLE.post(json.dumps(m)))
            if (_DOCK_HANDLE is not None and hasattr(_DOCK_HANDLE, "post"))
            else (lambda _m: None)
        )
        _CONTROLLER.handle_message(raw, post_fn)

    def _on_close() -> None:
        global _DOCK_HANDLE
        _DOCK_HANDLE = None

    _DOCK_HANDLE = ui.create_dock_panel(
        html=get_html(),
        title=f"{PLUGIN_NAME} v{PLUGIN_VERSION}",
        width=1120,
        height=720,
        on_message=_on_msg,
        on_close=_on_close,
        dock="right",
    )
    return _DOCK_HANDLE


def _close_dock() -> None:
    global _DOCK_HANDLE
    if _DOCK_HANDLE is not None:
        try:
            _DOCK_HANDLE.close()
        except Exception:
            pass
        _DOCK_HANDLE = None


_ScriptBase = getattr(getattr(orca, "script", None), "ScriptPluginCapabilityBase", object) if orca else object
_PagesBase = getattr(getattr(orca, "pages", None), "PagesPluginCapabilityBase", object) if orca else object
_PluginBase = getattr(orca, "base", object) if orca else object


class AnamorphicShadowPageCapability(_PagesBase):
    def get_name(self) -> str:
        return PLUGIN_NAME

    def has_config_ui(self) -> bool:
        return False

    def get_ui(self) -> str:
        return get_html()

    def get_html(self) -> str:
        return get_html()

    def on_message(self, raw: Any) -> None:
        post_fn = (lambda m: self.post_message(json.dumps(m))) if hasattr(self, "post_message") else (lambda _m: None)
        _CONTROLLER.handle_message(raw, post_fn)


class AnamorphicShadowScriptCapability(_ScriptBase):
    def get_name(self) -> str:
        return PLUGIN_NAME

    def on_unload(self) -> None:
        _close_dock()

    def execute(self) -> Any:
        if not orca:
            _run_self_test()
            return None
        _open_or_show_dock()
        return orca.ExecutionResult.success(f"{PLUGIN_NAME} v{PLUGIN_VERSION} ready.")


if orca and hasattr(orca, "plugin"):
    @orca.plugin
    class OrcaAnamorphicShadowStudioPlugin(_PluginBase):
        def register_capabilities(self) -> None:
            orca.register_capability(AnamorphicShadowScriptCapability)
            orca.register_capability(AnamorphicShadowPageCapability)


def _run_self_test() -> None:
    ctrl = AnamorphicShadowController()
    cases = [
        ("wall_frame_1pc", {"mode": "wall_frame", "frame_w": 72, "frame_h": 97, "box_depth": 32, "led_z": 40, "shadow_w": 460, "shadow_h": 420, "led_arm": True, "flat_pack": False}),
        ("wall_frame_flatpack", {"mode": "wall_frame", "frame_w": 72, "frame_h": 97, "box_depth": 32, "led_z": 40, "shadow_w": 460, "shadow_h": 420, "led_arm": True, "flat_pack": True}),
        ("wall_frame_photo", {"mode": "wall_frame", "frame_w": 108, "frame_h": 158, "box_depth": 36, "led_z": 46, "shadow_w": 520, "shadow_h": 480, "led_arm": True, "flat_pack": False}),
        ("projector_ams_clear", {"mode": "projector_box", "frame_w": 120, "frame_h": 75, "box_depth": 58, "tilt_deg": 24, "mask_mode": "ams_clear", "led_type": "led_5mm"}),
        ("projector_stencil", {"mode": "projector_box", "frame_w": 120, "frame_h": 75, "box_depth": 58, "tilt_deg": 20, "mask_mode": "stencil", "led_type": "tealight", "auto_bridges": True}),
    ]
    for label, spec in cases:
        out: List[Dict[str, Any]] = []
        p_req = dict(spec)
        p_req["action"] = "preview_3d"
        res_p = ctrl.handle_message(p_req, out.append)
        assert res_p.get("ok"), f"Preview failed for {label}: {res_p}"
        json.dumps(res_p)  # Verify strictly JSON-safe!
        assert res_p["open_edges"] == 0, f"Open edges in preview {label}: {res_p['open_edges']}"

        e_req = dict(spec)
        e_req["action"] = "export"
        e_req["format"] = "3mf"
        res = ctrl.handle_message(e_req, out.append)
        assert res.get("ok"), f"Export failed for {label}: {res}"
        assert res["meta"]["open_edges"] == 0, f"Open edges in export {label}: {res['meta']}"
        print(f"PASS {label:24s} -> {res['filename']:34s} | tris={res['meta']['tris']:6d} | open_edges=0 | {res['elapsed_ms']:5.1f} ms")

    # Verify independent <item> transforms in flat-pack 3MF
    out_fp: List[Dict[str, Any]] = []
    res_fp = ctrl.handle_message({"action": "export", "format": "3mf", "mode": "wall_frame", "flat_pack": True}, out_fp.append)
    with zipfile.ZipFile(io.BytesIO(base64.b64decode(res_fp["b64"])), "r") as zf:
        xml = zf.read("3D/3dmodel.model").decode("utf-8")
        assert xml.count("<item ") >= 3, f"Expected independent flat-pack items, got {xml.count('<item ')}"
    print(f"ALL {len(cases)} ANAMORPHIC SHADOW STUDIO v{PLUGIN_VERSION} TESTS PASSED (0 OPEN EDGES, JSON-SAFE 3D)!")


if __name__ == "__main__":
    _run_self_test()
