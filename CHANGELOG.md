# Changelog

## v1.1.1 (2026-12-25)
- **Nested-Hole Mask Geometry Fix & Sharper Projector Slides:** Preserved exact per-polygon outer-to-hole ownership from `contourpy` so nested line-art shapes with interior holes (such as hollow hearts, puzzle pieces, rings, or letters like O/A/B) inside the slide border are never swallowed, and increased projector slide resolution to `160×120` for crisper fine-line projections.
- **Complete 7-Language UI Localization:** Translated every preset chip, dropdown option, parameter label, tooltip, live HUD pill, and toast notification across English, Portuguese, Spanish, German, French, Chinese, and Japanese.
- **Printer-Preserving `.3MF` Export:** Removed embedded `Metadata/project_settings.config` from exported `.3MF` files so your active OrcaSlicer printer, filament, and process profiles remain untouched.
- **Wheel-Only Dependencies:** Replaced `rectpack` with a built-in MaxRects-BSSF 2D bin-packing engine and pinned `manifold3d<4` for faster, compilation-free installation across Windows, macOS, and Linux.