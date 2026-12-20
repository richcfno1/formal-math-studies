# Reproducing the block tables

The source headers on the generated tables record the original path of the generator. In this study it lives at [scripts/make_tables.py](../scripts/make_tables.py) and reads [the forty input rows](../scripts/substitutions.txt). Run `python -B scripts/make_tables.py --check` from the study directory. The separate [code checker](../scripts/check_codes.py) also checks coverage. The formal proof relies only on the in-tree Lean certificates.
