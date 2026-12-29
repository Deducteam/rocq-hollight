LIBNAME=HOLLight
PACKAGE=rocq-hollight

.SUFFIXES:

.PHONY: default
default: rocq.mk
	$(MAKE) -f rocq.mk

rocq.mk: _CoqProject
	rocq makefile --rocq-package $(PACKAGE) -f _CoqProject -o $@

VFILES := $(shell find . -maxdepth 2 -a -name '*.v')

_CoqProject: $(VFILES)
	echo -R . $(LIBNAME) $^ > $@

.PHONY: clean
clean: rocq.mk
	$(MAKE) -f rocq.mk $@
	rm -f _CoqProject rocq.mk rocq.mk.conf META.$(PACKAGE)

%:
	$(MAKE) -f rocq.mk $@
