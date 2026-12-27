# Invisible images, moment sweeps and optimal calibration in attenuated lattice tomography

**Proved in Lean 4.** A scanner reads an image one row at a time. Each register adds a shifted and scaled copy of its previous row. We can feed the output into the next register and observe all their final rows. Which pixels are ambiguous? How many additional measurements remove the ambiguity if some scanners fail?

The image has rational intensities on a finite mask. Along every scanned slope, the mask must intersect each lattice ray in a consecutive run or the empty set. A channel consists of an integer horizontal displacement per row and a nonzero rational gain. Each packet is a cascade of channels. Channels may repeat within one packet. Distinct packets must use disjoint sets of channel pairs. Repeating a channel in series measures successive binomial moments.

* Shrink the mask once for every register by retaining the pixels whose next ray step stays inside. The pixels left at the end form the **core**. Its size is the dimension of the ambiguity space. Prescribing the values of the image on the core is always possible and determines a unique completion of consistent data.
* For positive gains, reverse the shrinking steps, adjoining the shifted copy each time. The resulting **zone** is exactly the set of ambiguous pixels. A single pair of indistinguishable images differs everywhere in this zone.
* One fixed family of nonnegative integer measurement masks works simultaneously for every specified survival scenario and every subset of the extra probes. With $m$ extra readings, $e$ erasures and $f$ arbitrary replacements, recovery is possible exactly when each surviving core has at most $\max(0,m-e-2f)$ pixels.

On a $T$ by $W$ rectangle with $k$ registers of shifts $s_i$ the dimension is

$$
\max(0,T-k)\max\left(0,W-\sum_i|s_i|\right).
$$

The [technical notes](writeup/main.md) give the constructions and a counterexample with a gap in a ray. Surviving packet readings are exact and their identities are known at decoding. The fault budget applies to the extra scalar probes. The result is over rational images without sign or alphabet constraints.

## Proof map

| Modules | Principal results in `RayMask` |
| --- | --- |
| [Sweep](lean/Sweep.lean), [Separation](lean/Separation.lean), [Packets](lean/Packets.lean) | `coprime_tail`, `packet_iff`, `scan_weighted` |
| [Moments](lean/Moments.lean) | `moment_register`, `moments_iff` |
| [Masks](lean/Masks.lean), [Parametrization](lean/Parametrization.lean) | `shrink_all`, `factorization`, `ghosts_iff`, `dimension` |
| [Pixels](lean/Pixels.lean) | `core_coordinates`, `calibrated` |
| [Rows](lean/Rows.lean), [Drop](lean/Drop.lean), [Universal](lean/Universal.lean) | `witness_row`, `universal`, `rank_floor` |
| [Faults](lean/Faults.lean), [Calibration](lean/Calibration.lean) | `thin`, `suffix_collision`, `sharp_probes`, `design` |
| [Zone](lean/Zone.lean), [Rectangles](lean/Rectangles.lean), [Main](lean/Main.lean) | `simultaneous`, `pixel_ambiguity`, `harmless_holes`, `rectangular_design`, `missing_middle` |

## Origin

[Hajdu and Tijdeman, §3, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf#page=4) decompose images with vanishing ordinary line sums. Their [absorption theorem](https://math.unideb.hu/sites/default/files/inline-files/dtbook.pdf#page=16) already treats weighted data on boxes. Our questions concern repeated registers in a packet, the ambiguity zone on directionally convex masks and calibration across plans. [Metadata](metadata.json) records related work and search limits. The results have not been peer reviewed and priority remains unverified.

## Reproduction

Run these commands from the repository root with Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json).

```sh
python -B studies/attenuated-ray-ambiguity/scripts/check.py
python -B tools/verify_study.py studies/attenuated-ray-ambiguity
python -B tools/validate_repo.py --strict-clean
```

The Python test needs only the standard library. No result of that test is assumed by Lean. The verifier compiles with warnings as errors, checks the [audit](verification/audit.txt) and performs [kernel replay](verification/verification.txt).

The additional [Nanoda record](verification/nanoda.json) lists 160 targets, source and tool hashes, configuration and results. To repeat this separate check, compile all modules in dependency order, prepend the isolated build directory to `LEAN_PATH` with the same dependencies, and run `leanexport Main --` followed by the target names in order. Pipe the unmodified output to `nanoda_bin config.json` with the recorded `config` object as that file.
