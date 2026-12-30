LIBNAME=HOLLight
PACKAGE=rocq-hollight

MAKEFLAGS += -r -k -j$(shell nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1)

.PHONY: default
default: rocq.mk
	$(MAKE) -f rocq.mk

rocq.mk: _CoqProject
	rocq makefile --rocq-package $(PACKAGE) -f _CoqProject -o $@
	echo 'theory.vo: | make_complex_param.vo' >> $@
# Do not compile these two files at the same time: each one needs about
# 11 GB of memory, which is too much for GitHub runners limited to 16Go.

VFILES := $(shell find . -maxdepth 2 -a -name '*.v')

WARNINGS=-notation-overridden -notation-incompatible-prefix -ambiguous-paths -redundant-canonical-projection

_CoqProject: $(VFILES)
	echo -R . $(LIBNAME) $^ > $@

.PHONY: clean
clean: rocq.mk
	$(MAKE) -f rocq.mk $@
	rm -f _CoqProject rocq.mk rocq.mk.conf META.$(PACKAGE)

ALIGNMENTSFLAGS=$(foreach w,$(WARNINGS),-w $(w))
alignments.vo:
	@echo $(MAKE) -f rocq.mk $@
	@$(MAKE) COQEXTRAFLAGS="$(ALIGNMENTSFLAGS)" -f rocq.mk $@

%:
	$(MAKE) -f rocq.mk $@
