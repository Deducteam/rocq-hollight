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
	$(foreach w,$(WARNINGS),echo -arg -w -arg $(w) >> $@;)

.PHONY: clean
clean: rocq.mk
	$(MAKE) -f rocq.mk $@
	rm -f _CoqProject rocq.mk rocq.mk.conf META.$(PACKAGE)

%:
	$(MAKE) -f rocq.mk $@
