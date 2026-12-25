# `no-big-claims/twoband`

Shared Lean `v4.34.1` two-band spectral height library (`217` core modules, zero problem-specific proofs).

## Modules
- `TwoBand/Jets/` — Local truncated-Witt / Fontaine-prism jets, column capacities, and portal overlap bounds.
- `TwoBand/Archimedean/` — Archimedean kernel, polynomial deformation, cascade, and calibrated RPF bounds.
- `TwoBand/Calibration/` — Disconnected band placements, reverse-row sweeps, and `TheoremC`.
- `TwoBand/Volume/` — Chebotarev split-prime supply, neutral substitution, volume inequality, and calibrated graphs.
- `TwoBand/Height/` — Symmetric powers, null profiles, interlacing, packet coordinates, and metric flag assembly.
- `TwoBand/Core/` — Problem-agnostic `TwoBand.Core.two_band_spectral_height_ineq_lim` interface.
- `TwoBand/Quadratic/` — Reusable quadratic spectral height bounds (`quadratic_spectral_height_bound`, `quadratic_spectral_height_bound_three`).

## Downstream Conjectures Powered by This Engine
- `no-big-claims/oeis-a274721` (4 modules)
- `no-big-claims/oeis-a372457` (2 modules)
- `no-big-claims/oeis-a245046` (Piece 1 equal-parity effective ratio bound)

## Reproduce
```sh
OAI_MATH_DIR=/path/to/openai-math ./scripts/setup.sh
./scripts/verify.sh
```
