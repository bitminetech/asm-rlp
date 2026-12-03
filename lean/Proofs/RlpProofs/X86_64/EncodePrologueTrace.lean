import RlpProofs.X86_64.EncodeSizePrologue

namespace Rlp.X86_64

open X86

def encodeSaveTrace (base sp : Val) : List Event :=
  [stackEvent sp (traceMark base 0x3a0 1 [⟨.write, sp-8, 8⟩]),
   stackEvent (sp-8) (traceMark base 0x3a1 1 [⟨.write, sp-16, 8⟩]),
   stackEvent (sp-16) (traceMark base 0x3a2 2 [⟨.write, sp-24, 8⟩]),
   stackEvent (sp-24) (traceMark base 0x3a4 2 [⟨.write, sp-32, 8⟩]),
   stackEvent (sp-32) (traceMark base 0x3a6 2 [⟨.write, sp-40, 8⟩]),
   stackEvent (sp-40) (traceMark base 0x3a8 2 [⟨.write, sp-48, 8⟩])]

def encodeSetupTrace (base sp : Val) : List Event :=
  [stackEvent (sp-48) (traceMark base 0x3aa 4),
   stackEvent (sp-56) (traceMark base 0x3ae 3),
   stackEvent (sp-56) (traceMark base 0x3b1 3),
   stackEvent (sp-56) (traceMark base 0x3b4 3),
   stackEvent (sp-56) (traceMark base 0x3b7 3),
   stackEvent (sp-56) (traceMark base 0x3ba 5 [⟨.write, sp-64, 8⟩])]

end Rlp.X86_64
