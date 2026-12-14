module
public import P.M96793
public import P.M66245
public import P.M34407

@[expose] public section

namespace w387988.w607049.w618655

def w502727 (m m' : ℕ) : ℕ := max m ((m' + 1) ^ (m' + 1))

def w762873 (w : ℕ → ℕ) (m : ℕ) : ℕ := w502727 m (w m)

end w387988.w607049.w618655
