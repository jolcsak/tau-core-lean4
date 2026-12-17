.PHONY: build audit verify clean

build:
	lake build

audit:
	python3 -W error -B scripts/verify_axioms_and_sorry.py

verify: build audit

clean:
	rm -f audit_report.json
	lake clean
