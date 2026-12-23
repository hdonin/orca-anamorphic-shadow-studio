# Changelog

## [1.1.0] - 2026-12-21
- **Adaptive Auto Light/Dark Theme:** Added `@media (prefers-color-scheme: light)` styling to match OrcaSlicer's Light and Dark themes automatically.
- **Zero-Popup Runtime Hardening:** Preloaded `copy`, `encodings.cp437`, and `xml.etree.ElementTree` at module startup for 0 runtime filesystem `open` audit hooks during `.3mf` generation.


All notable changes to **Orca Anamorphic Shadow Studio** will be documented in this file.

## [1.0.0] - 2026-12-14
### Added
- Initial release of **Orca Anamorphic Shadow Studio** (`87.5 KiB`, 100% offline, strictly Low-Risk).
- **Wall-Mounted Shadow Frame** mode supporting TCG cards (`66×91 mm`), `10×15 cm` photos, `80×80 mm` emblems, and custom sizes with central `5 mm` LED arm and 1-Piece or 5-Piece Flat-Pack (`rectpack`) export.
- **Tabletop Anamorphic Projector Box** mode supporting `5mm Clear LED`, `10mm COB`, and `Tea Light 38mm` cradles with keystone-compensated slides in **2-Color AMS Clear + Black** or **1-Color Stencil Cutout + Auto-Bridges**.
- Live Split View combining **Wall Shadow Simulator** and **Interactive 3D Orbit Viewport**, 5 one-click presets, 6 built-in silhouettes, `PNG/JPG/SVG` upload, accented custom text, and 7 UI languages (`EN, PT, ES, DE, FR, ZH, JA`).
- Watertight `.3MF` / `.STL` export verified with `0 open edges` across all automated tests.
