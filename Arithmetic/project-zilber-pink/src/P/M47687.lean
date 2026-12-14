import P.M83538
import P.M58679

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.w245920.v413950
open Matrix MvPolynomial w933418 IsLocalRing
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} {D : w063846} (C : D.v410370) (w : v921748 p)

abbrev w022064 (y : w295602 D.n ℝ) (i j : Fin (C.r 3)) : ℂ := C.θ 3 y j / C.θ 3 y i
def U (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : w295602 D.n ℝ) : Prop := ∃ i, w151962 w C i y ∧ w.V.valuation (aeval (w022064 C y i) h) = 1
def w300491 (y : w295602 D.n ℝ) (v : Fin (C.r 3) → ℂ) : Prop := y ∈ D.X ∧ w810138.w478944 v (C.θ 3 y)
variable {C w}
theorem w422235 (z : w.V) : w.V.valuation z = 1 ↔ residue w.V z ≠ 0 :=
  (w.V.valuation_eq_one_iff z).symm.trans (residue_ne_zero_iff_isUnit z).symm
theorem w620971 (z : w.V) : w.V.valuation z < 1 ↔ residue w.V z = 0 :=
  (w.V.valuation_lt_one_iff z).symm.trans (residue_eq_zero_iff z).symm
theorem w947739 : residue w.V p = 0 := (w620971 _).1 w.lt
theorem w118183 {y : w295602 D.n ℝ} {i : Fin (C.r 3)} (c : w151962 w C i y) {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) :
    U C w h y ↔ w.V.valuation (aeval (w022064 C y i) h) = 1 := by
  refine ⟨fun ⟨i', c', e⟩ => ?_, fun e => ⟨i, c, e⟩⟩
  have a : w022064 C y i = fun j => w022064 C y i i' * w022064 C y i' j := funext fun j => by
    have := c'.2.1
    simp only [w022064]; field_simp
  have b : w.V.valuation (w022064 C y i i') = 1 := (w.V.valuation_eq_one_iff ⟨_, c.2.2.1 i'⟩).1
    (IsUnit.of_mul_eq_one ⟨_, c'.2.2.1 i⟩ (Subtype.ext ((congrFun a i).symm.trans (div_self c.2.1))))
  rw [a, w443571 hh, map_mul, map_pow, b, e, one_pow, one_mul]
theorem w418043 {y : w295602 D.n ℝ} {i : Fin (C.r 3)} (u : U C w (X i) y) : w151962 w C i y := by
  obtain ⟨i', ⟨hy, n, m, T, hT, t⟩, e⟩ := u
  rw [aeval_X] at e
  have a : ∀ j, w.V.valuation (w022064 C y i j) = w.V.valuation (w022064 C y i' j) := fun j => by
    rw [← div_one (w.V.valuation (w022064 C y i' j)), ← e, ← map_div₀, div_div_div_cancel_right₀ n]
  refine ⟨hy, fun z => ?_, fun j => ?_, T, hT, fun j hj => (a j).trans (t j hj)⟩
  · simp [w022064, z] at e
  · rw [← w.V.valuation_le_one_iff, a, w.V.valuation_le_one_iff]; exact m j
theorem w093729 {y : w295602 D.n ℝ} {i : Fin (C.r 3)} (c : w151962 w C i y) : U C w (X i) y := ⟨i, c, by simp [w022064, c.2.1]⟩
theorem w359140 {y : w295602 D.n ℝ} (c : w605271 w C y) : w467740 w C 3 0 y y := c.imp fun _ c => ⟨c, c, fun _ _ _ => by simp⟩
theorem w300491.v376620 {y : w295602 D.n ℝ} {i : Fin (C.r 3)} (h : y ∈ D.X) (n : C.θ 3 y i ≠ 0) : w300491 C y (w022064 C y i) :=
  ⟨h, _, n, funext fun _ => (mul_div_cancel₀ _ n).symm⟩
theorem w300491.w942729 {y : w295602 D.n ℝ} {v v'} {c : ℂ} (h : w300491 C y v) (e : ∀ j, v j = c * v' j) : w300491 C y v' := by
  obtain ⟨h, t, n, q⟩ := h
  have q' : C.θ 3 y = (t * c) • v' := funext fun j => by simp [q, e, mul_assoc]
  exact ⟨h, t * c, fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y h (by rw [q', z, zero_smul]), q'⟩
theorem w300491.w499190 {y y' : w295602 D.n ℝ} {v} (h : w300491 C y v) (h' : w300491 C y' v) : ∃ γ ∈ D.w499190 3, y' = v089970 γ y := by
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨h', t', n', q'⟩ := h'
  exact ((C.base 3 three_pos dvd_rfl).1.sep y h y' h').1 ⟨t' / t, div_ne_zero n' n, by rw [q, q', smul_smul, div_mul_cancel₀ _ n]⟩
theorem w300491.v089970 {y : w295602 D.n ℝ} {v} (h : w300491 C y v) {γ} (g : γ ∈ D.w499190 3) : w300491 C (v089970 γ y) v := by
  have m := (C.wf _ _ _ _ ((C.one y h.1 _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)).2.1
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨t', n', q'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h _ m).2 ⟨γ, g, rfl⟩
  exact ⟨m, t' * t, mul_ne_zero n' n, by rw [q', q, smul_smul]⟩
theorem w300491.w538610 {y y' : w295602 D.n ℝ} {v v'} (h : w300491 C y v) (h' : w300491 C y' v') {τ : ℂ ≃+* ℂ} (z : τ (C.ζ 3) = C.ζ 3)
    (e : ∀ j, τ (v j) = v' j) : ∃ u, C.w180751 τ y y' u := by
  obtain ⟨a, b⟩ := C.ex 3 τ three_pos dvd_rfl z
  obtain ⟨y₁, u, m, c⟩ := a y h.1
  obtain ⟨-, h₁, t₁⟩ := b y y₁ u m c
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨γ, g, rfl⟩ := (w300491.w942729 (C := C) (c := τ t) ⟨h₁, t₁⟩ fun j => by simp [q, e]).w499190 h'
  exact ⟨_, C.mul _ _ _ _ _ _ _ m ((C.one y₁ h₁ _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)⟩
theorem w300491.v964276 {y : w295602 D.n ℝ} {v} (h : w300491 C y v) (i j) : w022064 C y i j = v j / v i := by
  obtain ⟨-, t, n, q⟩ := h
  simp [w022064, q, mul_div_mul_left _ _ n]
variable {s : v088177} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem w851343 {g : w132440 C s K N} {x : g.R →+* ℂ} {y : w295602 D.n ℝ} {E} (o : g.w662836 x y E) :
    y ∈ D.X ∧ C.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = w022064 C y g.i j := by
  obtain ⟨hy, -, e, -⟩ := g.fr x y E o
  have n : C.θ 3 y g.i ≠ 0 := fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y hy (funext fun j => by
    rw [← e, z, mul_zero]; rfl)
  exact ⟨hy, n, fun j => eq_div_of_mul_eq n (e j)⟩
theorem w724553 {g : w132440 C s K N} {x : g.R →+* ℂ} {y : w295602 D.n ℝ} {E} (o : g.w662836 x y E) : w300491 C y fun j => x (g.f j) :=
  (funext (w851343 o).2.2).symm ▸ w300491.v376620 (w851343 o).1 (w851343 o).2.1
theorem w191519 {g : w132440 C s K N} {x : g.R →+* w.V} {y : w295602 D.n ℝ} {E} (o : g.w662836 (w.V.subtype.comp x) y E) : w151962 w C g.i y := by
  obtain ⟨hy, n, e⟩ := w851343 o
  obtain ⟨T, hT, t⟩ := g.w344779
  exact ⟨hy, n, fun j => (congrArg (· ∈ w.V) (e j)).mp (x (g.f j)).2, T, hT, fun j hj =>
    (congrArg w.V.valuation (e j)).symm.trans ((w.V.valuation_eq_one_iff _).1 ((t j hj).map x))⟩
variable [hp : Fact p.Prime]
abbrev w770129 (p : ℕ) (R : Type) [CommRing R] : R →+* R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.mk _
omit hp in
theorem v708161 {R : Type} [CommRing R] {r : R} : w770129 p R r = 0 ↔ (p : R) ∣ r :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def w693447 (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (x : R →+* S) : R ⧸ Ideal.span {(p : R)} →+* S ⧸ Ideal.span {(p : S)} :=
  Ideal.Quotient.lift _ ((w770129 p S).comp x) fun r hr => v708161.2 (by simpa using map_dvd x (Ideal.mem_span_singleton.1 hr))
theorem val {a : w289150 w C s 3} {i f} (c : v209447 a i f) {x y E} (o : a.w662836 x y E) (h : MvPolynomial (Fin (C.r 3)) ℤ) :
    (x (aeval f h) : ℂ) = aeval (w022064 C y i) h :=
  (w303928 (w.V.subtype.comp x) f h).trans (congrArg (aeval · h) (funext (c x y E o).2))
def w878349 (c a : w289150 w C s 3) (η : a.R →+* c.R) : Prop := ∀ x y E, c.w662836 x y E → ∃ E', a.w662836 (x.comp η) y E'
def w123711 (a : w289150 w C s 3) (g : w132440 C s K N) (j : g.R →+* a.R) : Prop :=
  ∀ x y E, a.w662836 x y E → ∃ E', g.w662836 (w.V.subtype.comp (x.comp j)) y E'
theorem w123711.w074208 {a : w289150 w C s 3} {g : w132440 C s K N} {j : g.R →+* a.R} (h : w123711 a g j) : v209447 a g.i fun l => j (g.f l) :=
  fun x y E o => (h x y E o).elim fun _ o => ⟨w191519 o, (w851343 o).2.2⟩
theorem w878349.w074208 {c a : w289150 w C s 3} {η} (h : w878349 c a η) {i f} (k : v209447 a i f) : v209447 c i fun l => η (f l) :=
  fun x y E o => (h x y E o).elim fun _ o => k _ _ _ o
theorem w115587 {a : w289150 w C s 3} {i f} (c : v209447 a i f) {x y E} (o : a.w662836 x y E) : w300491 C y fun j => x (f j) :=
  (funext (c x y E o).2).symm ▸ w300491.v376620 (c x y E o).1.1 (c x y E o).1.2.1
structure w013798 (𝒢 : Set (w132440 C s K N)) (𝔱 : w508236 D.n) (𝒜 : Set (w289150 w C s 3)) : Prop where
  all : ∀ a ∈ 𝒜, ∀ x, ∃ y E, a.w662836 x y E
  dom : ∀ a ∈ 𝒜, IsDomain (a.R ⧸ Ideal.span {(p : a.R)})
  w074208 : ∀ a ∈ 𝒜, ∃ i f, v209447 a i f
  eta : ∀ a ∈ 𝒜, ∀ i f, v209447 a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => w770129 p a.R (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => w770129 p a.R (f j)))).subtype.Etale
  fin : ∃ 𝓕 ⊆ 𝒜, 𝓕.Finite ∧ ∀ y, w605271 w C y → ∃ a ∈ 𝓕, ∃ x E, a.w662836 x y E
  w700060 : ∀ y, w605271 w C y → ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ j x E, w123711 a g j ∧ a.w662836 x y E
  w844389 : ∀ k h h', h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y, U C w h y) → (∃ y, U C w h' y) → ∃ y, U C w (h * h') y
  red : ∀ y y' i, w151962 w C i y → w151962 w C i y' → (∀ j, w.V.valuation (w022064 C y i j - w022064 C y' i j) < 1) → w467740 w C 3 0 y y'
  meet : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ x x' y E E', a.w662836 x y E → b.w662836 x' y E' → ∃ c ∈ 𝒜, ∃ η η', w878349 c a η ∧ w878349 c b η'
  ord : ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ ι φ δ j, w123711 a g ι ∧ Lift a φ ∧ w940399 D D (p ^ j) δ ∧ (∀ t ∈ 𝔱, δ *ᵥ t = t) ∧
    ∀ x y E, a.w662836 x y E → ∃ γ ∈ D.w499190 3, ∃ E', a.w662836 (x.comp φ) (v159054 δ (v089970 γ y)) E'
  w620623 : ∀ a ∈ 𝒜, ∀ x : a.R →+* ResidueField w.V, ∃ x' : a.R →+* w.V, (residue w.V).comp x' = x
variable {𝒢 : Set (w132440 C s K N)} {𝔱 : w508236 D.n} {𝒜 : Set (w289150 w C s 3)} (A : w013798 𝒢 𝔱 𝒜) {a : w289150 w C s 3} (ha : a ∈ 𝒜)
include A ha
theorem w013798.w345994 {r : a.R} (n : ¬ (p : a.R) ∣ r) : ∃ x y E, a.w662836 x y E ∧ w.V.valuation (x r) = 1 := by
  haveI := A.dom a ha
  haveI := v207062 w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), w947739])
  obtain ⟨f, e, -⟩ := a.w368920
  obtain ⟨ψ, h⟩ := v749107 e (ResidueField w.V) (mt v708161.1 n)
  obtain ⟨x, hx⟩ := A.w620623 a ha (ψ.comp (w770129 p a.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  exact ⟨x, y, E, o, (w422235 _).2 (DFunLike.congr_fun hx r ▸ h)⟩
variable {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R} (c : v209447 a i f)
include c
theorem w013798.v122109 : w770129 p a.R (f i) = 1 := by
  rw [← sub_eq_zero, ← map_one (w770129 p a.R), ← map_sub, v708161]
  by_contra n
  obtain ⟨x, y, E, o, e⟩ := A.w345994 ha n
  have : x (f i) = 1 := Subtype.ext (((c x y E o).2 i).trans (div_self (c x y E o).1.2.1))
  simp [this] at e
theorem w013798.v121055 {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : ¬ ∃ y, U C w h y) : (p : a.R) ∣ aeval f h := by_contra fun m => by
  obtain ⟨x, y, E, o, e⟩ := A.w345994 ha m
  exact n ⟨y, i, (c x y E o).1, val c o h ▸ e⟩
theorem w013798.w001567 {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) : (p : a.R) ∣ aeval f h ↔ ¬ ∃ y, U C w h y := by
  refine ⟨fun d ⟨y₀, u₀⟩ => ?_, A.v121055 ha c⟩
  obtain ⟨𝓕, w582664, w379032, w321856⟩ := A.fin
  let J := fun (b : w289150 w C s 3) (h : MvPolynomial (Fin (C.r 3)) ℤ) => ∃ i f, v209447 b i f ∧ (p : b.R) ∣ aeval f h
  have key : ∀ b ∈ 𝒜, J b h ∨ ∃ k h, IsHomogeneous h k ∧ J b h ∧ ∃ y, U C w h y := fun b hb => by
    refine or_iff_not_imp_right.2 fun n => ?_
    obtain ⟨i', f', c'⟩ := A.w074208 b hb
    haveI := A.dom a ha
    haveI := A.dom b hb
    obtain ⟨_, e, -⟩ := a.w368920
    obtain ⟨_, e', -⟩ := b.w368920
    refine ⟨i', f', c', v708161.1 ((w303928 _ _ _).trans (dim e e' (w608306 (A.eta a ha i f c)) (A.v122109 ha c) (fun k P hP z => ?_) hh
      ((w303928 _ _ _).symm.trans (v708161.2 d))))⟩
    exact (w303928 _ _ _).symm.trans (v708161.2 (A.v121055 ha c fun u => n ⟨k, P, hP, ⟨i', f', c', v708161.1 ((w303928 _ _ _).trans z)⟩, u⟩))
  have : ∃ k h, IsHomogeneous h k ∧ (∀ b ∈ 𝓕, J b h) ∧ ∃ y, U C w h y := by
    clear w321856
    induction 𝓕, w379032 using Set.Finite.induction_on with
    | empty => exact ⟨k, h, hh, fun _ => False.elim, y₀, u₀⟩
    | @insert b 𝓕 _ _ ih =>
      obtain ⟨k₁, h₁, a₁, b₁, y₁, i₁, c₁, u₁⟩ := ih ((Set.subset_insert _ _).trans w582664)
      obtain ⟨k₂, h₂, a₂, b₂, y₂, i₂, c₂, w188269⟩ := (key b (w582664 (Set.mem_insert _ _))).elim (fun j => ⟨k, h, hh, j, y₀, u₀⟩) id
      have t₁ := a₁.mul (isHomogeneous_X_pow (R := ℤ) i₁ k₂)
      have t₂ := (isHomogeneous_X_pow (R := ℤ) i₂ k₁).mul a₂
      refine ⟨_, _, t₁.mul t₂, fun b' hb' => ?_, A.w844389 _ _ _ t₁ t₂ ⟨y₁, i₁, c₁, by simp [w022064, c₁.2.1, u₁]⟩
        ⟨y₂, i₂, c₂, by simp [w022064, c₂.2.1, w188269]⟩⟩
      rcases hb' with rfl | hb'
      · obtain ⟨i, f, c, d⟩ := b₂
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_left _).mul_left _⟩
      · obtain ⟨i, f, c, d⟩ := b₁ b' hb'
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_right _).mul_right _⟩
  obtain ⟨k, h, hh, j, y, u⟩ := this
  obtain ⟨b, hb, x, E, o⟩ := w321856 y (u.imp fun _ => And.left)
  obtain ⟨i, f, c, r, d⟩ := j b hb
  have := (w118183 (c x y E o).1 hh).1 u
  rw [← val c o, w422235, d, map_mul, map_natCast, map_mul, w947739, zero_mul] at this
  exact this rfl
theorem w013798.v062926 {x y E} (o : a.w662836 x y E) (σ : w.V →+* w.V) (n : ∀ z : w.V, w.V.valuation (z - σ z : ℂ) < 1)
    (e : ∀ j, σ (x (f j)) = x (f j)) : σ.comp x = x := by
  obtain ⟨y', E', o'⟩ := A.all a ha (σ.comp x)
  obtain ⟨γ, g, q⟩ := (w115587 c o').w499190 (v := fun j => σ (x (f j))) (by simpa only [e] using w115587 c o)
  refine ((a.w739387 x y E o y).1 (w359140 (a.fr x y E o).1)).unique ⟨⟨E' * γ⁻¹.1.map (Int.castRingHom ℂ),
    ((a.fr _ _ _ o').2.2 _ _).2 ⟨γ, g, q, ?_⟩⟩, fun _ => n _⟩ ⟨⟨E, o⟩, fun _ => by simp⟩
  show E' * γ⁻¹.1.map (Int.castRingHom ℂ) * γ.1.map (Int.castRingHom ℂ) = E'
  rw [Matrix.mul_assoc, ← Matrix.map_mul, γ.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
omit c
theorem w013798.w103272 (k : ℕ) {r : a.R} (h : ∀ x : a.R →+* w.V, (p : w.V) ^ k ∣ x r) : (p : a.R) ^ k ∣ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := ih fun x => (pow_dvd_pow _ k.le_succ).trans (h x)
    refine pow_succ (p : a.R) k ▸ mul_dvd_mul_left _ (by_contra fun n => ?_)
    obtain ⟨x, -, -, -, e⟩ := A.w345994 ha n
    have := h x
    rw [map_mul, map_pow, map_natCast, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at this
    obtain ⟨z, q⟩ := this
    rw [w422235, q, map_mul, w947739, zero_mul] at e
    exact e rfl
theorem w013798.w368920 {b : w289150 w C s 3} (hb : b ∈ 𝒜) {η} (h : w878349 b a η) : (w693447 p η).Etale := by
  obtain ⟨i, f, c⟩ := A.w074208 a ha
  refine w420786 _ (w533269 (A.eta a ha i f c)) (w533269 (A.eta b hb i _ (h.w074208 c))) fun P e => ?_
  obtain ⟨k, Q, hh, t⟩ := hom i P
  rw [← t _ _ (A.v122109 ha c), ← w303928] at e ⊢
  exact v708161.2 ((A.w001567 ha c hh).2 ((A.w001567 hb (h.w074208 c) hh).1 (w303928 η f Q ▸ v708161.1 e)))
theorem w013798.w067924 {b : w289150 w C s 3} (hb : b ∈ 𝒜) : ∃ c ∈ 𝒜, ∃ η η', w878349 c a η ∧ w878349 c b η' := by
  obtain ⟨i, f, c⟩ := A.w074208 a ha
  obtain ⟨i', f', c'⟩ := A.w074208 b hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := v207062 w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), w947739])
  let k := AlgebraicClosure (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
  obtain ⟨ψ, w842588⟩ : ∃ ψ : (a.R ⧸ Ideal.span {(p : a.R)}) →+* k, Function.Injective ψ := ⟨(algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).comp
    (algebraMap _ _), fun _ _ h => IsFractionRing.injective (a.R ⧸ Ideal.span {(p : a.R)}) (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
      ((algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).injective h)⟩
  have key : ∀ n (h : MvPolynomial _ ℤ), h.IsHomogeneous n →
      (aeval (fun j => w770129 p b.R (f' j)) h = 0 ↔ aeval (fun j => ψ (w770129 p a.R (f j))) h = 0) := fun n h hh => by
    rw [← w303928, ← w303928 ψ, ← w303928, map_eq_zero_iff _ w842588, v708161, v708161, A.w001567 ha c hh, A.w001567 hb c' hh]
  have n : ψ (w770129 p a.R (f i')) ≠ 0 := by simpa [A.v122109 hb c'] using key 1 _ (isHomogeneous_X ℤ i')
  obtain ⟨ψ', e⟩ := ext (w608306 (A.eta b hb i' f' c')) (fun j => (ψ (w770129 p a.R (f i')))⁻¹ * ψ (w770129 p a.R (f j))) fun P => by
    obtain ⟨k, h, hh, t⟩ := hom i' P
    rw [← t _ _ (A.v122109 hb c'), ← t _ (fun j => (ψ (w770129 p a.R (f i')))⁻¹ * ψ (w770129 p a.R (f j))) (inv_mul_cancel₀ n), w443571 hh,
      key k h hh, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero n))]
  obtain ⟨_, w368920, -⟩ := a.w368920
  obtain ⟨_, et', -⟩ := b.w368920
  obtain ⟨χ, χ', r⟩ := w766462 w368920 et' ψ ψ' (ResidueField w.V)
  obtain ⟨x, hx⟩ := A.w620623 a ha (χ.comp (w770129 p a.R))
  obtain ⟨x', hx'⟩ := A.w620623 b hb (χ'.comp (w770129 p b.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  obtain ⟨y', E', o'⟩ := A.all b hb x'
  have r' : ∀ l, residue w.V (x (f l)) = residue w.V (x (f i')) * residue w.V (x' (f' l)) := fun l =>
    (DFunLike.congr_fun hx _).trans ((r _ _ _ (by rw [e, mul_inv_cancel_left₀ n])).trans
      (congrArg₂ _ (DFunLike.congr_fun hx _).symm (DFunLike.congr_fun hx' _).symm))
  have n' : residue w.V (x (f i')) ≠ 0 := left_ne_zero_of_mul (r' i ▸ (DFunLike.congr_fun hx (f i)).trans_ne (by
    rw [RingHom.comp_apply, A.v122109 ha c, map_one]; exact one_ne_zero))
  have ch : w151962 w C i' y := w418043 ⟨i, (c x y E o).1, by rw [← val c o, aeval_X]; exact (w422235 _).2 n'⟩
  obtain ⟨x'', ⟨⟨E'', w696705⟩, -⟩, -⟩ := (b.w739387 x' y' E' o' y).1 (A.red y' y i' (c' x' y' E' o').1 ch fun j => by
    have := (w620971 (x' (f' j) - ⟨_, ch.2.2.1 j⟩)).2 (by
      rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ n' ?_
      rw [← r', ← map_mul]
      refine congrArg _ (Subtype.ext ?_)
      have := ch.2.1
      rw [MulMemClass.coe_mul, (c x y E o).2, (c x y E o).2]; field_simp)
    rwa [AddSubgroupClass.coe_sub, (c' x' y' E' o').2] at this)
  exact A.meet a ha b hb x x'' y E E'' o w696705
theorem w013798.v481252 (w895915 : w380013.w557007) {b : w289150 w C s 3} (hb : b ∈ 𝒜) {i f i' f'} (c : v209447 a i f) (c' : v209447 b i' f') {W k : Type}
    [CommRing W] [Field k] [IsAlgClosed k] (w364621 : IsAdicComplete (Ideal.span {(p : W)}) W) (e : (W ⧸ Ideal.span {(p : W)}) ≃+* k)
    (x : a.R →+* W) (w842588 : ∀ r, (p : W) ∣ x r → (p : a.R) ∣ r) :
    ∃ x' : b.R →+* W, (∀ r, (p : W) ∣ x' r → (p : b.R) ∣ r) ∧ ∀ l, x (f l) = x (f i') * x' (f' l) := by
  obtain ⟨d, hd, η, η', v, v'⟩ := A.w067924 ha hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := A.dom d hd
  obtain ⟨ψ, q, w690209⟩ := w307637 (A.w368920 ha hd v) (e.toRingHom.comp (w693447 p x)) (e.injective.comp ((injective_iff_map_eq_zero _).2 fun r h => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact v708161.2 (w842588 r (v708161.1 h))))
  have q' : ∀ r, w770129 p W (x r) = e.symm (ψ (w770129 p d.R (η r))) := fun r => e.eq_symm_apply.2 (DFunLike.congr_fun q (w770129 p a.R r)).symm
  obtain ⟨φ, w368920, w785716⟩ := a.w368920
  obtain ⟨ζ, ⟨w617143, w020316⟩, -⟩ := w895915 p _ d.R (fun i => η (a.t i)) ⟨d.w589363, d.w619158⟩ ⟨_, w993818 w368920 (A.w368920 ha hd v), fun i => congrArg _ (w785716 i)⟩
    W _ w364621 (Ideal.mem_span_singleton_self _) ((e.symm.toRingHom.comp ψ).comp (w770129 p d.R)) (fun i => x (a.t i)) fun i => q' _
  obtain rfl : ζ.comp η = x := (w895915 p _ a.R a.t ⟨a.w589363, a.w619158⟩ a.w368920 W _ w364621 (Ideal.mem_span_singleton_self _) ((w770129 p W).comp x)
    (fun i => x (a.t i)) fun _ => rfl).unique ⟨RingHom.ext fun r => (DFunLike.congr_fun w617143 (η r)).trans (q' r).symm, w020316⟩ ⟨rfl, fun _ => rfl⟩
  refine ⟨ζ.comp η', fun r h => v708161.1 (w199234 (A.w368920 hb hd v') (w690209 (e.symm.injective ?_))), fun l => ?_⟩
  · rw [map_zero, map_zero, map_zero]
    exact (DFunLike.congr_fun w617143 (η' r)).symm.trans (v708161.2 h)
  · refine (congrArg ζ (sub_eq_zero.1 ((v387518.1 d.w619158).1 _ fun n => A.w103272 hd n fun ξ => ?_))).trans (map_mul _ _ _)
    obtain ⟨y, E, o⟩ := A.all d hd ξ
    have := (v'.w074208 c' ξ y E o).1.2.1
    rw [sub_zero, map_sub, map_mul, show ξ (η (f l)) = ξ (η (f i')) * ξ (η' (f' l)) from Subtype.ext (by
      rw [MulMemClass.coe_mul, (v.w074208 c ξ y E o).2, (v.w074208 c ξ y E o).2, (v'.w074208 c' ξ y E o).2]; field_simp), sub_self]
    exact dvd_zero _
omit A ha hp in
theorem w932147 (y : w295602 D.n ℝ) : v159054 (D := D) (D' := D) 1 y = y := by
  rw [v159054, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
omit A ha in
theorem w147498 (w895915 : w380013.w557007) (e : w380013.w579524 D C p)
    (w620623 : ∀ a ∈ e.𝒜 3, ∀ x : a.R →+* ResidueField e.w.V, ∃ x' : a.R →+* e.w.V, (residue e.w.V).comp x' = x) :
    w013798 e.𝒢 e.𝔱 (e.𝒜 3) := by
  have w628036 : ∀ {c a : w289150 e.w C e.s 3} {η g}, Over c a η g 1 → w878349 c a η := fun h x y E o =>
    let ⟨_, E', _, o', _⟩ := h.2.2.2 x y E o; ⟨E', w932147 y ▸ o'⟩
  have un : ∀ {h y}, w265173 e.w C (map (algebraMap ℤ _) h) y ↔ U C e.w h y := fun {h y} =>
    exists_congr fun i => and_congr_right fun _ => by rw [aeval_map_algebraMap]
  have ws : ∀ {h}, (∃ y, U C e.w h y) → ∃ y ∈ D.v460018 ⊤ D.y₀, w265173 e.w C (map (algebraMap ℤ _) h) y := fun ⟨y, u⟩ =>
    ⟨y, ⟨u.elim fun _ c => c.1.1, (Pi.basisFun ℝ _).sum_repr (y - D.y₀) ▸ sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by simp [w729349, Pi.single_apply, apply_ite]⟩)⟩, un.2 u⟩
  have w733344 : ∀ y, w605271 e.w C y → ∃ a ∈ e.𝒜 3, ∃ g ∈ e.𝒢, ∃ j x E, w123711 a g j ∧ a.w662836 x y E := fun y h => by
    obtain ⟨g, hg, x, E, o, m⟩ := e.w672876.2.2.2.w511153 p hp.out e.fix.1 e.w y h
    obtain ⟨a, ha, j, x', q, -, -, on⟩ := e.w369873.w700060 g hg (x.codRestrict e.w.V m) y E o
    exact ⟨a, ha, g, hg, j, x', E, fun x y E o => ⟨E, (on x y E).1 o⟩, (on x' y E).2 (q.symm ▸ o)⟩
  refine ⟨e.w369873.all, fun a h => (e.w369873.phi _ a h).1, fun a h => (e.w369873.fn _ a h).imp fun _ => Exists.imp fun _ => And.left,
    e.w369873.eta _, e.w369873.fin 1 (Nat.coprime_one_left p), w733344, fun k h h' a b c d => ?_,
    fun y y' i a b c => (e.w883369.red y y').2 ⟨i, a, b, c⟩, fun a ha b hb x x' y E E' o o' => ?_, ?_, w620623⟩
  · obtain ⟨_, α, -, -, -, -, u⟩ := e.w883369.dense.1 k _ _ (a.map _) (b.map _) (ws c) (ws d)
    exact ⟨_, un.1 (by rwa [_root_.map_mul])⟩
  · obtain ⟨c, hc, η, η', _, _, _, v, v', -⟩ := e.w369873.meet _ a ha b hb x x' y E E' o o'
    exact ⟨c, hc, η, η', w628036 v, w628036 v'⟩
  obtain ⟨k, h, -, ⟨i, ch, -⟩, -⟩ := e.w883369.w602365.2
  obtain ⟨a, ha, g, hg, j, x, E, w991681, on⟩ := w733344 D.y₀ ⟨i, ch⟩
  haveI := (e.w369873.phi _ a ha).1
  haveI : CharP (a.R ⧸ Ideal.span {(p : a.R)}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (w770129 p a.R), v708161])
  obtain ⟨φ, ⟨q, -⟩, -⟩ := w895915 p _ a.R a.t ⟨a.w589363, a.w619158⟩ a.w368920 a.R _ a.w619158 (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => a.t i ^ p) fun i => by simp [frobenius_def]
  have w384715 : Lift a φ := fun f => Ideal.Quotient.eq.1 (by simpa [frobenius_def] using DFunLike.congr_fun q f)
  have h1 : D.Hom D 1 := ⟨fun x => by simp, fun y hy => (congrArg (· ∈ D.X) (w932147 y)).mpr hy⟩
  have hk : w940399 D D 1 1 := by
    refine ⟨one_pos, h1, 1, h1, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp
  obtain ⟨b, hb, η, c, x', φ', v, -, -, l', fl⟩ := e.w369873.can _ a ha φ x _ E w384715 on
    (e.w369873.hs _ a ha φ 1 1 x E w384715 (Nat.coprime_one_left p) hk ((w932147 _).symm ▸ on))
  obtain ⟨⟨n, hn⟩, t, -⟩ := e.w883369.w698839
  refine ⟨b, hb, g, hg, η.comp j, φ', e.δ, n, fun x y E o => (w628036 v x y E o).elim fun _ => w991681 _ _ _, l', hn, t, fun x y E o => ?_⟩
  obtain ⟨γ, hγ, -, _, E', -, o', -⟩ := e.w369873.ord b hb φ' l' fl x y E o
  have : v159054 (D := D) (D' := D) (e.δ * w277309 γ.1) y = v159054 (D := D) (D' := D) e.δ (v089970 γ y) := by
    rw [v159054, v159054, v089970, mulVec_mulVec]
    congr 1
    ext i j
    simp [mul_apply]
  exact ⟨γ, hγ, E', this ▸ o'⟩

end w581521.w245920.v413950
