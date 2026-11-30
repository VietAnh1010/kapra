EXAMPLES := $(wildcard examples/*.v)

build: Makefile.rocq
	$(MAKE) -f Makefile.rocq
.PHONY: build

check-examples: $(EXAMPLES:.v=.check)
.PHONY: check-examples

examples/%.check: examples/%.v build
	rocq repl -batch -Q kapra kapra -Q examples examples -l $< > /dev/null

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean
.PHONY: clean

cleanall: Makefile.rocq
	$(MAKE) -f Makefile.rocq cleanall
	rm Makefile.rocq Makefile.rocq.conf
.PHONY: cleanall

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o $@
