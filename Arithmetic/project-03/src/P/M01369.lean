module
public import P.M97651
public import P.M63635
public import P.M50570
public import P.M95527
import P.M08139

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {d : ℕ}

structure w936449 (s : w119141) (d : ℕ) (Ω : Type) : Type 1 where
  w623496 : s.σ.Γ → w566519 s.σ.g d
  X : Ω → w194980 s.σ.g d
  J : Ω → ℝ
  e : ∀ o, Fin (w738265 s.σ.g d) → (X o).K
  C : ∀ o, w433795 w623496 (X o) (e o)
  size_le : ∀ o, (X o).size ≤ J o
  admissible : ∀ o, (X o).v162710 (J o) (e o)
  w949280 : ∀ i, (fun o => (C o).π.coeff i) ∈ w314732 (fun o => (X o).F) J
  w070338 : ∀ i, (fun o => (C o).a i) ∈ w314732 (fun o => (X o).F) J

abbrev w936449.v276569 {Ω : Type} (V : w936449 s d Ω) : Type := w314732 (fun o => (V.X o).F) V.J

abbrev w936449.v080867 {Ω : Type} (V : w936449 s d Ω) (o : Ω) : V.v276569 →+* (V.X o).F :=
  w314732.v080867 o

structure w084521 (hT : w177396) (s : w119141) (d : ℕ) (Ω : Type) : Type 1 extends w936449 s d Ω where
  f : ∀ o, w962455 s.σ.g → (X o).K
  lam : Ω → w962455 s.σ.g → ℝ
  w630835 : ℕ
  w946033 : ℝ
  reduced : ∀ o (k : v413650 s.σ.g), w707386 ((X o).w404988 k.1) (((C o).w215121 hT).v922057 ((X o).w404988 k.1) k.1)
    (((C o).w215121 hT).norm s.w387067 k.1) (w630835 * ((discr (X o).F).natAbs : ℝ) ^ w630835) (fun a => f o ⟨k, a⟩)
    fun a => lam o ⟨k, a⟩
  bounded : ∀ i, w030277 X J e (w623496 s.σ.w827718) i.1.1 fun o => f o i
  w885716 : ∀ o i, 0 < lam o i
  w205103 : ∀ o i, |Real.log (lam o i)| ≤ w946033 * J o

theorem w194980.w985024 {g : ℕ} (X : w194980 g d) : 1 ≤ X.size :=
  w964611 _

theorem w194980.w582833 {g : ℕ} (X : w194980 g d) : w439130.v896959.w627752 X.F ≤ X.size :=
  w839491 _

theorem w936449.v207317 {Ω : Type} (V : w936449 s d Ω) (o : Ω) : 1 ≤ V.J o :=
  (V.X o).w985024.trans (V.size_le o)

theorem w506154 (a : ℝ) : a ≤ 1 * max 1 a := by
  rw [one_mul]
  exact le_max_right _ _

private def w314732.w004912 {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) :
    w314732 F H →+* w314732 (fun o => F (φ o)) H' where
  toFun x := ⟨fun o => x.1 (φ o), w314732.v661282 φ C hH x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem w179269.v661282 {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}
    (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) {w : ∀ o, K o}
    (hw : w ∈ w179269 F H x y) :
    (fun o => w (φ o)) ∈ w179269 (fun o => F (φ o)) H' (fun o => x (φ o)) (fun o => y (φ o)) := by
  obtain ⟨P, Q, h⟩ := hw
  set ψ := w314732.w004912 (F := F) φ C hH
  have w000881 : ∀ (R : (w314732 F H)[X][Y]) o, w822991 (fun o => x (φ o)) (fun o => y (φ o)) o
      (R.map (mapRingHom ψ)) = w822991 x y (φ o) R := fun R o => by
    simp only [w576631, Polynomial.map_map, Polynomial.mapRingHom_comp]
    rfl
  exact ⟨P.map (mapRingHom ψ), Q.map (mapRingHom ψ), fun o => by rw [w000881, w000881]; exact h (φ o)⟩
theorem w030277.v663963 {g : ℕ} {Ω Ω' : Type} {X : Ω → w194980 g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (w738265 g d) → (X o).K} {c : ℕ} {la : Fin 3 → Fin (w738265 g d) → Fin (c + 1)} {k : ℕ}
    {t : ∀ o, (X o).K} (h : w030277 X J e la k t) (φ : Ω' → Ω) :
    w030277 (fun o => X (φ o)) (fun o => J (φ o)) (fun o => e (φ o)) la k fun o => t (φ o) :=
  ⟨fun o => h.mem (φ o), w179269.v661282 φ 1 (fun _ => w506154 _) h.bounded⟩

def w936449.v663963 {Ω Ω' : Type} (V : w936449 s d Ω) (φ : Ω' → Ω) : w936449 s d Ω' where
  w623496 := V.w623496
  X o := V.X (φ o)
  J o := V.J (φ o)
  e o := V.e (φ o)
  C o := V.C (φ o)
  size_le o := V.size_le (φ o)
  admissible o := V.admissible (φ o)
  w949280 i := w314732.v661282 (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).π.coeff i) φ 1 (fun _ => w506154 _) (V.w949280 i)
  w070338 i := w314732.v661282 (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).a i) φ 1 (fun _ => w506154 _) (V.w070338 i)

def w084521.v663963 {hT : w177396} {Ω Ω' : Type} (V : w084521 hT s d Ω) (φ : Ω' → Ω) :
    w084521 hT s d Ω' where
  tow936449 := V.tow936449.v663963 φ
  f o := V.f (φ o)
  lam o := V.lam (φ o)
  w630835 := V.w630835
  w946033 := V.w946033
  reduced o := V.reduced (φ o)
  bounded i := (V.bounded i).v663963 φ
  w885716 o := V.w885716 (φ o)
  w205103 o := V.w205103 (φ o)

structure w119141.w026923 (s : w119141) : Prop where
  w865349 : s.β.w885911
  w215328 : s.β.w153885
  injective : Function.Injective (Sum.elim (fun w391106 : s.σ.Γ × Fin 3 => s.σ.s w391106.1 w391106.2) s.basis)
  ne : ∀ l i, s.β.w776222 l ≠ s.basis i

end w439130.w250134
