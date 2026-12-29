"""Read the successive profiles, ordered from the known endpoint outwards."""

from importlib import import_module


def profiles():
    from extensions.depth import settings

    result = [import_module("extensions.depth." + name) for name in settings.EARLIER]
    return [*result, settings]


def inputs(bands):
    return sorted({kind + tag for cfg in bands for kind, tags in cfg.INPUTS.items() for tag in tags})
