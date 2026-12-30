LIBNAME=HOLLight
PACKAGE=rocq-hollight

# FIXME: set to -j1 for github CI to pass
# because github runners are limited to 16Go of memory
MAKEFLAGS += -r -k -j1 #$(shell nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1)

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

%: rock.mk
	$(MAKE) -f rocq.mk $@
