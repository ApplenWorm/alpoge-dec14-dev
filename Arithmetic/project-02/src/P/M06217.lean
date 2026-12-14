import P.M04239

namespace w439130.w902588

def w418154 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
  (t : Ω), v696127 L t → ∀ X : Frame Ω F, ∃ C : v861911 L F t, C.X = X

def w270799 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  [w030724 Ω F] (t : Ω), v696127 L t → 2 ≤ w236986 Ω F → ∀ (X : Frame Ω F) (b : w267866 L t),
    ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 X b.1 M ∧ S.w252693 ∧ S.w591428

def w845019 : Prop := w460624 fun _ _ _ _ _ _ _ _ _ _ C => w092911 (C.ν 1) (C.X.R 1 0) ∧
  w180682 (C.ν 1) (C.X.R 1 0) = C.la ∧ ∀ n ≥ (1 : ℤ), w180682 (C.ν n) (C.X.R n 0) =
    (6 * n ^ 2 - 6 * n + 1) * w180682 (C.ν 1) (C.X.R 1 0) - n * (n - 1) / 2 * C.v426578

namespace v262029

def w294616 : Prop := w381578 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ x, M.sp x ∉ S.v259673 → ∀ k ≥ (1 : ℤ),
  ∀ y ∈ S.w380327 1 (M.push (Finsupp.single x k)),
    ∃ q ∈ X.R 1 (Finsupp.single x k), (∀ i, M.w393737 X 1 i q ≤ 1) ∧ M.w785338 X 1 q = y

def w863515 : Prop := w460624 fun _ _ _ _ _ _ _ _ _ _ C => w092911 (C.ν 1) (C.X.R 1 0)

end v262029

end w439130.w902588
