CC      ?= gcc
CFLAGS  := -O3 -march=native -std=c99 -Wall -Wextra -Wpedantic
DEBUG_F := -O1 -g -std=c99 -Wall -Wextra -Wpedantic -fsanitize=address,undefined
TARGET  := bin/nexovium_sat_v2

.PHONY: all portable debug test reproduce clean help

all: $(TARGET)

$(TARGET): src/nexovium_sat_v2.c src/tri_paradigm_l0.h
	@mkdir -p bin
	$(CC) $(CFLAGS) src/nexovium_sat_v2.c -o $(TARGET)

portable: src/nexovium_sat_v2.c src/tri_paradigm_l0.h
	@mkdir -p bin
	$(CC) -O3 -std=c99 -Wall -Wextra -Wpedantic src/nexovium_sat_v2.c -o $(TARGET)

debug: src/nexovium_sat_v2.c src/tri_paradigm_l0.h
	@mkdir -p bin
	$(CC) $(DEBUG_F) src/nexovium_sat_v2.c -o $(TARGET)_debug

test: $(TARGET)
	python3 scripts/test_suite.py --solver ./$(TARGET)

reproduce: $(TARGET)
	python3 scripts/reproduce_results.py --solver ./$(TARGET)

clean:
	rm -f $(TARGET) $(TARGET).exe $(TARGET)_debug *_nexovium_result.txt *.drat *.ncrt

help:
	@echo "Targets:"
	@echo "  make           - Build optimized native binary (ISO C99 -O3 -march=native)"
	@echo "  make portable  - Build portable binary without -march=native"
	@echo "  make debug     - Build AddressSanitizer + UBSan debug binary"
	@echo "  make test      - Build and run the 25-case closure & Tri-Paradigm cert suite"
	@echo "  make reproduce - Run standalone reproducibility verification"
	@echo "  make clean     - Remove binaries and temporary artifacts"
