LIBNAME=HOLLight
PACKAGE=rocq-hollight

.SUFFIXES:

.PHONY: default
default: rocq.mk
	$(MAKE) -f rocq.mk

rocq.mk: _CoqProject
	rocq makefile --rocq-package $(PACKAGE) -f _CoqProject -o $@

VFILES := $(wildcard *.v)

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
