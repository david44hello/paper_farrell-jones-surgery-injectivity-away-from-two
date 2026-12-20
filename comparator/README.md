# Comparator setup

This directory holds `Challenge.lean`, `comparator.json`, and `lakefile.toml` for running `lake comparator` against the `FarrellJonesAwayFrom2` solution library.

To reproduce the comparison in a fresh directory containing `FarrellJonesAwayFrom2/`, `FarrellJonesAwayFrom2.lean`, `Challenge.lean`, `comparator.json`, `lakefile.toml`, `lean-toolchain`, and `lake-manifest.json`, run:

```bash
lake comparator
lake comparator --paranoid
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
