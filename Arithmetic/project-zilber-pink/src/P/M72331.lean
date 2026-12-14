import P.M56581
import P.M95694
import P.M09462
import P.M45324
import P.M68850
import P.M11057

set_option autoImplicit false
noncomputable section
namespace w399838.C.J
open Matrix w581521 w581521.w704916
structure w529675 (U : Type) (n N : ℕ) where
  w733626 : Fin n → U → U → Prop
  z : Fin n → U
  β : Fin N → U
  w920593 : Fin n → Fin N → U
  h : ∀ l r, w733626 l (β r) (w920593 l r)
abbrev v522024 (n : ℕ) := Bool ⊕ Fin n
abbrev w247873 (U : Type) (n : ℕ) := (Option (Fin n) × U × U) ⊕ (Fin n × Fin n)
section
variable {U A A' : Type} [Fintype U] [CommRing A] [CommRing A'] {n N : ℕ} (I : w529675 U n N)
def w703694 (w : v522024 n → Matrix U (Fin N) A) (κ : Option (Fin n) → Matrix U U A) (T : Matrix (Fin n) (Fin n) A)
    (Γ : Fin n → Matrix (Fin N) (Fin N) A) (e : Matrix (Fin N) (Fin N) A) : Prop :=
  (∀ i u u', I.w733626 i u u' → (w (.inl false) * Γ i + w (.inr i)) u = w (.inl false) u') ∧
  w (.inl true) * e = κ none * w (.inl false) ∧
  (κ none * w (.inl false)).submatrix I.z id = T * (w (.inl false)).submatrix I.z id ∧
  ∀ i, (κ (some i) * w (.inl false) + κ none * (w (.inl false) * Γ i + w (.inr i))).submatrix I.β id =
    ∑ l, T l i • (κ none * w (.inl false)).submatrix (I.w920593 l) id
def w647678 (w : v522024 n → Matrix U (Fin N) A) (k : w247873 U n → A) := w703694 I w (fun o => of fun u v => k (.inl (o, u, v))) (of fun b i => k (.inr (b, i)))
def v023515 (π : A →+* A) (d : Fin n → Derivation ℤ A A) : v522024 n → A → A
  | .inl false => id
  | .inl true => π
  | .inr i => d i
def w349351 (d : Fin n → Derivation ℤ A A) (κ : U → U → A) (t : Fin n → A) : w247873 U n → A
  | .inl (none, u, v) => κ u v
  | .inl (some i, u, v) => d i (κ u v)
  | .inr (b, i) => d i (t b)
variable {I} {w : v522024 n → Matrix U (Fin N) A} {k : w247873 U n → A} {Γ : Fin n → w427199 N A} {e : w427199 N A} (φ : A →+* A')
theorem w647678.map (h : w647678 I w k Γ e) : w647678 I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ) := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => ?_, Matrix.ext fun p k => ?_, Matrix.ext fun p k => ?_, fun i => Matrix.ext fun p k => ?_⟩
  on_goal 1 => have := congrArg φ (congrFun (a i u u' n) k)
  on_goal 2 => have := congrArg φ (congrFun₂ b p k)
  on_goal 3 => have := congrArg φ (congrFun₂ c p k)
  on_goal 4 => have := congrArg φ (congrFun₂ (d i) p k)
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem w647678.v074346 (f : Function.Injective φ) (h : w647678 I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ)) :
    w647678 I w k Γ e := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => f ?_, Matrix.ext fun p k => f ?_, Matrix.ext fun p k => f ?_,
    fun i => Matrix.ext fun p k => f ?_⟩
  on_goal 1 => have := congrFun (a i u u' n) k
  on_goal 2 => have := congrFun₂ b p k
  on_goal 3 => have := congrFun₂ c p k
  on_goal 4 => have := congrFun₂ (d i) p k
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem w647678.w868153 (h : w647678 I w k Γ e) (i : Fin n) : (w (.inl false)).submatrix I.β id * Γ i =
    (w (.inl false)).submatrix (I.w920593 i) id - (w (.inr i)).submatrix I.β id :=
  eq_sub_of_add_eq (funext fun r => h.1 i _ _ (I.h i r))
omit [Fintype U] in
theorem solve {B X : w427199 N A} {Y : w427199 N A'} (u : IsUnit B.det) (h : B.map φ * Y = X.map φ) : Y = (B⁻¹ * X).map φ := by
  rw [Matrix.map_mul, ← h, ← Matrix.mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ φ.map_zero φ.map_one,
    Matrix.one_mul]
theorem v105279 (f : Function.Injective φ) (u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det)
    (h : ∃ Γ e, w647678 I (fun o => (w o).map φ) (φ ∘ k) Γ e) : ∃ Γ e, w647678 I w k Γ e := by
  obtain ⟨Γ, e, h⟩ := h
  have a := funext fun i => solve φ (u false) (Y := Γ i) (X := (w (.inl false)).submatrix (I.w920593 i) id - (w (.inr i)).submatrix I.β id)
    ((h.w868153 i).trans (Matrix.map_sub _ φ.map_sub _ _).symm)
  have b := solve φ (u true) (Y := e) (X := ((of fun u v => k (.inl (none, u, v))) * w (.inl false)).submatrix I.β id)
    ((congrArg (·.submatrix I.β id) h.2.1).trans (congrArg (submatrix · I.β id)
      (Matrix.map_mul (f := φ) (L := of fun u v => k (.inl (none, u, v))) (M := w (.inl false))).symm))
  rw [a, b] at h
  exact ⟨_, _, h.v074346 φ f⟩

theorem w293545 {α β γ : Type} [Fintype β] (d : Derivation ℤ A A) (M : Matrix α β A) (M' : Matrix β γ A) :
    (M * M').map d = M.map d * M' + M * M'.map d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {π : A →+* A} {d : Fin n → Derivation ℤ A A} {κ : Matrix U U A} {t : Fin n → A} {j : Matrix U (Fin N) A}
theorem w098801 {m : ℕ} {ρ : Matrix U (Fin m) A} {V : Matrix (Fin N) (Fin m) A} {W : Matrix (Fin m) (Fin N) A} {g : w427199 m A}
    (w957165 : j * V = ρ) (w285451 : V * W = 1) (a : ∀ i u u', I.w733626 i u u' → ρ.map (d i) u = ρ u') (b : ρ.map π * g = κ * ρ)
    (c : ∀ b, (κ * ρ) (I.z b) = ∑ i, d i (t b) • ρ (I.z i))
    (e : ∀ i r, (κ * ρ).map (d i) (I.β r) = ∑ l, d i (t l) • (κ * ρ) (I.w920593 l r)) :
    ∃ Γ e, w647678 I (fun o => j.map (v023515 π d o)) (w349351 d κ t) Γ e := by
  have w247127 : ρ * W = j := by rw [← w957165, Matrix.mul_assoc, w285451, Matrix.mul_one]
  have w187560 : ∀ i, j * (V.map (d i) * W) + j.map (d i) = ρ.map (d i) * W := fun i => by
    rw [← w957165, w293545, Matrix.add_mul, Matrix.mul_assoc, w285451, Matrix.mul_one, Matrix.mul_assoc, add_comm]
  have w850106 : κ * j = κ * ρ * W := by rw [Matrix.mul_assoc, w247127]
  refine ⟨fun i => V.map (d i) * W, V.map π * g * W, fun i u u' h => ?_, ?_, ?_, fun i => ?_⟩
  · exact (congrFun (w187560 i) u).trans ((congrArg (· ᵥ* W) (a i u u' h)).trans (congrFun w247127 u'))
  · change j.map π * _ = κ * j
    rw [w850106, ← b, ← w957165, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  · change (κ * j).submatrix I.z id = (of fun b i => d i (t b)) * j.submatrix I.z id
    rw [w850106, ← w247127]
    funext p
    refine (congrArg (· ᵥ* W) (c p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply (M := of fun b i => d i (t b))]
    rfl
  · change (κ.map (d i) * j + κ * (j * (V.map (d i) * W) + j.map (d i))).submatrix I.β id =
      ∑ l, d i (t l) • (κ * j).submatrix (I.w920593 l) id
    rw [w187560, w850106, ← w247127, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← w293545]
    funext p
    refine (congrArg (· ᵥ* W) (e i p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply]
    rfl
theorem flat (h : w647678 I (fun o => j.map (v023515 π d o)) (w349351 d κ t) Γ e) {Z : w427199 N A} (z : Z * j.submatrix I.β id = 1)
    (ch : ∀ i a, d i (π a) = ∑ l, d i (t l) * π (d l a)) (i : Fin n) :
    e.map (d i) + e * Γ i = (∑ l, d i (t l) • (Γ l).map π) * e := by
  have b : ∀ f : Fin N → U, (j.submatrix f id).map π * e = (κ * j).submatrix f id := fun f => congrArg (·.submatrix f id) h.2.1
  have g : ∀ l, j.submatrix I.β id * Γ l = j.submatrix (I.w920593 l) id - (j.submatrix I.β id).map (d l) := h.w868153
  have c : ((κ * j).submatrix I.β id).map (d i) + (κ * j).submatrix I.β id * Γ i = ∑ l, d i (t l) • (κ * j).submatrix (I.w920593 l) id := by
    refine Eq.trans ?_ (h.2.2.2 i)
    change ((κ * j).map (d i) + κ * j * Γ i).submatrix I.β id = (κ.map (d i) * j + κ * (j * Γ i + j.map (d i))).submatrix I.β id
    rw [w293545, Matrix.mul_add, Matrix.mul_assoc, add_assoc, add_comm (κ * j.map _)]
  have f : ((j.submatrix I.β id).map π).map (d i) = ∑ l, d i (t l) • ((j.submatrix I.β id).map (d l)).map π :=
    Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact ch i _
  have z' : Z.map π * (j.submatrix I.β id).map π = 1 := by rw [← Matrix.map_mul, z, Matrix.map_one _ π.map_zero π.map_one]
  simp only [← b] at c
  generalize j.submatrix I.β id = B at *
  refine (IsUnit.of_mul_eq_one_right _ z').mul_left_cancel ?_
  rw [w293545, f, add_assoc, ← eq_sub_iff_add_eq', mul_assoc, ← mul_add] at c
  rw [c]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, g,
    Matrix.map_sub _ π.map_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

section
variable {P : w544874 A N n} (ok : P.v364617)
include ok
theorem w210497 (i : Fin n) (r : w295602 N A) : (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) =
    (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i + (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := by
  funext j
  have a : (of fun j => r ᵥ* P.c j).map (P.d i) j = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) :=
    congrFun (w293545 (P.d i) (of fun _ : Unit => r) (P.c j)) ()
  have b : ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j = r ᵥ* v654344 P.c ((P.Γ i)ᵀ j) := by
    rw [v654344, vecMul_sum]
    funext k
    simp only [vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, of_apply]
  change (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j = (of fun j => r ᵥ* P.c j).map (P.d i) j + (r ᵥ* P.c j) ᵥ* P.Γ i +
    ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, sub_eq_iff_eq_add.1 (ok.w107538 i j), vecMul_add, vecMul_add]
  abel
theorem v598741 [NoZeroDivisors A] [CharZero A] : ∃ X : Matrix (Fin N) (Fin n) A, P.l * X = 1 := by
  have a : v654344 P.c P.h *ᵥ P.h = 0 := funext fun k => by
    refine add_self_eq_zero.1 ?_
    simp only [v654344, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring
  have b : P.l *ᵥ P.h = 0 := neg_eq_zero.1 (by rw [← neg_mulVec, ← ok.w779923.2, ← mulVec_mulVec, a, mulVec_zero])
  refine ⟨(of fun i => P.d i ∘ P.h - P.Γ i *ᵥ P.h)ᵀ, Matrix.ext fun p i => ?_⟩
  have c : P.d i (P.l p ⬝ᵥ P.h) = (P.d i ∘ P.l p) ⬝ᵥ P.h + P.l p ⬝ᵥ (P.d i ∘ P.h) :=
    congrFun₂ (w293545 (P.d i) P.l (of fun k (_ : Unit) => P.h k)) p ()
  have e : (P.d i ∘ P.l p + P.l p ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.w076561 i p
  rw [show P.l p ⬝ᵥ P.h = 0 from congrFun b p, map_zero] at c
  rw [add_dotProduct, ← dotProduct_mulVec] at e
  change P.l p ⬝ᵥ (P.d i ∘ P.h - P.Γ i *ᵥ P.h) = _
  rw [dotProduct_sub, Matrix.one_apply]
  simp only [eq_comm (a := p)]
  split_ifs at e ⊢ <;> linear_combination -c - e
end
end

open K (w219439 w779472 v921748 w299855 w673381 w523590 w335949 w975141 w601798 Sc w946645 o097893)
open w397618 (w534253 w057085 Is w340002)
open M (w594299 v132643 v893965 w467740 v785579)
structure w947202 (F : ℕ → ℕ) : Prop where
  g : w265480 F
  w296653 : K.w879633
  wi : K.w403636
  w575353 : K.w210990
  r1 : M.w758404 F
  w293067 : w176375 F
  w344057 : w721651 F
section
variable {F : ℕ → ℕ} {R R' : ℕ} {α β γ σ : Type} [v405338 ℂ α] [v405338 ℂ β] [v405338 ℂ γ] [Fintype σ] {a : α} {x : β}
theorem w504751 (h : w816339 ℂ R a x) (l : R ≤ R') : w816339 ℂ R' a x := fun j => (h j).imp fun _ k => ⟨w060607.w172116 k.1 l, k.2⟩
theorem w230881 {y : σ → β} : w816339 ℂ R a y ↔ ∀ i, w816339 ℂ R a (y i) := ⟨fun h i j => h (i, j), fun h j => h j.1 j.2⟩
theorem w572892 {y : γ} (h : w816339 ℂ R a x) (h' : w816339 ℂ R a y) : w816339 ℂ R a (x, y) := Sum.rec h h'
theorem w166445 {c : γ} (h : w816339 ℂ R x c) : w816339 ℂ R (a, x) c := fun j => by
  obtain ⟨P, p, e, t, n⟩ := h j
  have v : ∀ t : ℂ, ev (K := ℂ) ((a, x), t) (MvPolynomial.rename (Sum.map Sum.inr id) P) = ev (x, t) P := fun t =>
    (MvPolynomial.eval_rename _ _ _).trans (congrArg (MvPolynomial.eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  exact ⟨_, w060607.w100780 (Sum.inr_injective.sumMap Function.injective_id) p, (v _).trans e, t, (v t).trans_ne n⟩
variable (H : w947202 F) (b : w524132 R) {f : β → γ} (i : ℕ) (hf : w523590 w864701 (w975141 ((w601798 H.g b).w774495 i)) f 30)
theorem w020604 (j : ℕ) (l : j ≤ 36 := by omega) : A j ((w601798 H.g b).v836415 i) ≤ (w601798 H.g b).v836415 (i + 4) :=
  (K.w349825 H.g (n := 4) l _).trans_eq ((Function.iterate_add_apply F 4 i R).symm.trans (congrArg (F^[·] R) (add_comm 4 i)))
include hf
theorem w217668 (x : β) : w816339 ℂ (A 32 ((w601798 H.g b).v836415 i)) x (f x) :=
  ((H.wi β γ _ ((w975141 ((w601798 H.g b).w774495 i)).w774495 30) (w219439.v153197 hf.g.c).le (w219439.r hf.g.c).le _ hf.g.h () x _ rfl).2
    (Set.countable_singleton (f x))).1
theorem v510590 (c : v811181 ℂ α ≤ R) (h : w816339 ℂ ((w601798 H.g b).v836415 i) a x) : w816339 ℂ ((w601798 H.g b).v836415 (i + 5)) a (f x) := fun j =>
  w504751 (H.r1 α β _ ((w601798 H.g b).w774495 (i + 4)) (c.trans ((w601798 H.g b).up (i := 0))) ((w219439.v153197 hf.g.c).le.trans (w020604 H b i 30)) a x _
    (w504751 h (w601798 H.g b).up) (w166445 fun _ => w504751 (w217668 H b i hf x) (w020604 H b i 32) j)) ((w601798 H.g b).v639272 _).ge ()
theorem w822039 (h : w436018 ℂ ((w601798 H.g b).v836415 i) x) : w436018 ℂ ((w601798 H.g b).v836415 (i + 4)) (f x) := fun j =>
  w060607.w758391 (H.w575353.1 β γ _ ((w975141 ((w601798 H.g b).w774495 i)).w774495 32) ((w219439.v153197 hf.g.c).le.trans (w060607.w894628 (by omega) _))
    ((w219439.r hf.g.c).le.trans (w060607.w894628 (by omega) _)) x _ (fun j => w060607.w758391 (h j) (w060607.w214441 32 _)) (w217668 H b i hf x) j)
    (w020604 H b i 33)
end

section
variable {T : w534253} {m : T.w558391} {n R R' : ℕ} (a : w688233 m n) {x ξ : T.X} {B : Subgroup T.G} {ι : Type}
theorem w249396 (h : v132643 m R) (l : R ≤ R') : v132643 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.w377051 h.2.2.2.2.2 l⟩
theorem w895944 {f : T.R} (h : w467740 m R f) : ∃ p : (m.κ → ℂ) → ℂ, w704041 ℂ R p ∧ ∀ x, T.ev x f = p (w594299 m x) := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨fun y => MvPolynomial.aeval y P, fun _ => ⟨MvPolynomial.rename (·, ()) (MvPolynomial.map (algebraMap w340002 ℂ) P),
    w060607.w100780 (Prod.mk_left_injective ()) ⟨le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) p.1, fun μ => ?_⟩,
    fun y => ((MvPolynomial.eval_rename (·, ()) (fun j => y j.1) _).trans (MvPolynomial.eval_map (algebraMap w340002 ℂ) y P)).symm⟩, fun x => w306219 m x P⟩
  rw [MvPolynomial.coeff_map]
  exact K.P.w174985 _ (p.2 μ)
theorem w482179 : T.v593690 (T.k * (T.n + 1) + 2) (m.z (a.I 0) * m.J a.I) := by
  rw [mul_comm (m.z _)]
  exact w466728 (j := 1) (v169275.P.w689833 a.I) (m.w617143 _)
theorem w468010 (h : v893965 ξ) (hx : a.w231743 x) (g : T.G) : a.w231743 (g • ξ) := fun e => hx (by
  rw [← inv_inv g, ← w183613, map_eq_zero_iff _ h, map_eq_zero_iff _ (T.ρ _).injective] at e
  rw [e, map_zero])
theorem w229157 (q : w340002) : Val B x (w286230 T q) q := ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, w537094, w895001 q, w445786,
  by simp, by rw [map_one, mul_one, w285644], by rw [map_one, mul_one]; exact ((T.ev x).commutes q).symm⟩
theorem v082918 (s : Finset ι) {f : ι → T.F} {v : ι → ℂ} (h : ∀ i, Val B x (f i) (v i)) : Val B x (∑ i ∈ s, f i) (∑ i ∈ s, v i) :=
  Finset.sum_hom_rel (r := Val B x) w122873 fun i _ _ => w025700 (h i)
theorem w699750 [Fintype ι] {g : T.G} {π : T.F →+* T.F} (p : w497977 g π) (o : v522024 n) (c : ι → w340002) (f : ι → T.F) :
    v023515 π a.d o (∑ i, w286230 T (c i) * f i) = ∑ i, w286230 T (c i) * v023515 π a.d o (f i) := by
  have e : ∀ q, π (w286230 T q) = w286230 T q := fun q => T.φ.injective (by
    rw [p, w285644, P.w584038]; exact congrArg _ ((T.ρ _).commutes q))
  rcases o with (_ | _) | i
  exacts [rfl, by simp only [v023515, map_sum, map_mul, e], by
    simp only [v023515, map_sum, Derivation.leibniz, w089470, mul_zero, add_zero, smul_eq_mul]]
abbrev v174850 (κ : Type) [Fintype κ] (R d : ℕ) := {p : Fin (R + 1) × (κ → Fin (R * d + 1)) // ∑ i, (p.2 i).1 = d * p.1.1}
def v481252 {κ : Type} [Fintype κ] (R d : ℕ) (i : κ) (p : (κ → ℂ) → ℂ) (y : κ → ℂ) (μ : v174850 κ R d) : ℂ :=
  (∏ j, y j ^ (μ.1.2 j).1) / (y i * p y) ^ μ.1.1.1
open Classical in
theorem w935510 (hx : a.w231743 x) (R : ℕ) {p : (m.κ → ℂ) → ℂ} (hp : ∀ x, T.ev x (m.J a.I) = p (w594299 m x)) :
    ∃ φ : v174850 m.κ R (T.k * (T.n + 1) + 2) → T.F, (∀ x, a.w231743 x → ∀ μ, Val m.Γ x (φ μ) (v481252 R _ (a.I 0) p (w594299 m x) μ)) ∧
      ∀ f, w878349 R m a (fun _ => True) f → ∃ c : _ → w340002, f = ∑ μ, w286230 T (c μ) * φ μ := by
  have dg : ∀ μ : v174850 m.κ R (T.k * (T.n + 1) + 2), T.v593690 ((T.k * (T.n + 1) + 2) * μ.1.1.1) (∏ j, m.z j ^ (μ.1.2 j).1) := fun μ s x => by
    simp only [← μ.2, map_prod, map_pow, w197550.1 (m.w617143 _) s x, mul_pow, pow_one, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  choose φ hφ using fun μ => (T.w101846 _).2 ⟨_, _, _, dg μ, w193000 (w482179 a) μ.1.1.1, rfl⟩
  have w579066 : ∀ e, T.ι ((m.z (a.I 0) * m.J a.I) ^ e) ≠ 0 := fun e => by rw [map_pow]; exact pow_ne_zero _ (w990099 hx)
  refine ⟨φ, fun x h μ => ?_, ?_⟩
  · have e : T.ev x ((m.z (a.I 0) * m.J a.I) ^ μ.1.1.1) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h
    refine ⟨_, _, Finset.prod_induction _ (· ∈ T.v062926 m.Γ) (fun _ _ => w240558) w537094 fun j _ => w023302 (P.w053239 j) _, _,
      w023302 (w240558 (P.w053239 _) (m.w353905 _)) _, dg μ, w193000 (w482179 a) _, e, by rw [hφ, div_mul_cancel₀ _ (w579066 _)],
      (eq_div_iff e).1 ?_⟩
    simp only [v481252, map_prod, map_pow, map_mul, hp, w594299]
  rintro f ⟨e, le, Φ, fx, -, d, q⟩
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : MvPolynomial m.κ w340002, Q.IsHomogeneous (e * (T.k * (T.n + 1) + 2)) ∧ MvPolynomial.aeval m.z Q = Φ := by
    obtain ⟨Q, rfl⟩ : ∃ Q, MvPolynomial.aeval m.z Q = Φ := (Algebra.adjoin_range_eq_range_aeval w340002 m.z).le ((m.full _).1 fx)
    have := w169096 d (fun i => w032366 m (Q.homogeneousComponent_isHomogeneous i))
      ((congrArg _ Q.sum_homogeneousComponent.symm).trans (map_sum _ _ _))
    by_cases h : e * (T.k * (T.n + 1) + 2) ∈ Finset.range (Q.totalDegree + 1)
    exacts [⟨_, Q.homogeneousComponent_isHomogeneous _, (this.1 _ h).trans (if_pos rfl)⟩,
      ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, (map_zero _).trans (this.2 h).symm⟩]
  have : Nonempty (v174850 m.κ R (T.k * (T.n + 1) + 2)) := ⟨⟨0, by simp⟩⟩
  choose! μ h1 h2 using fun ν (h : ν ∈ Q.support) => show ∃ μ : v174850 m.κ R (T.k * (T.n + 1) + 2), μ.1.1.1 = e ∧ ∀ j, (μ.1.2 j).1 = ν j from
    have s : ∑ j, ν j = e * (T.k * (T.n + 1) + 2) := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.1 h)
    ⟨⟨(⟨e, Nat.lt_succ_of_le le⟩, fun j => ⟨ν j, Nat.lt_succ_of_le (((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq s).trans (Nat.mul_le_mul_right _ le))⟩), s.trans (mul_comm _ _)⟩, rfl, fun _ => rfl⟩
  refine ⟨fun μ' => ∑ ν ∈ Q.support with μ ν = μ', Q.coeff ν, Eq.trans (T.φ.injective ?_)
    ((Finset.sum_fiberwise Q.support μ fun ν => w286230 T (Q.coeff ν) * φ (μ ν)).symm.trans (Finset.sum_congr rfl fun μ' _ => ?_))⟩
  · rw [← map_pow, ← eq_div_iff (w579066 e)] at q
    rw [q, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν h => ?_
    rw [map_mul, map_mul, w285644, hφ, h1 ν h, mul_div_assoc, Finset.prod_congr rfl fun j _ => congrArg (m.z j ^ ·) (h2 ν h j)]
  · rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν h => by rw [(Finset.mem_filter.1 h).2]
end

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : Sc) [K.w439279 w864701 s] {κ U V M : Type} [Fintype κ] [Fintype U] [Fintype V] [Fintype M] {n N R d : ℕ}
  [w219439 s (Fintype.card κ) 0] [w219439 s (Fintype.card U) 0] [w219439 s (Fintype.card V) 0] [w219439 s (Fintype.card M) 0] [w219439 s n 0] [w219439 s N 0]
theorem w858927 {α β : Type} [v405338 ℂ α] [v405338 ℂ β] {f : α → β} {j : ℕ} [h : w335949 w864701 s (fun p : α × Unit => f p.1) j] (l : j ≤ 26 := by decide) :
    w523590 w864701 s f 30 :=
  have := w219439.r h.p.g.c
  have := w219439.v153197 (w219439.v153197 h.p.g.c).le
  have i : v921748 ℂ s (fun p : α × β => p) (max j j + 1) := .id'
  have q : w299855 ℂ s (fun p : α × β => ((p.1, ()), p.2)) (max j j + 1) :=
    ⟨i.c, Sum.rec (Sum.rec (fun y => i.h (.inl y)) (·.elim)) fun y => i.h (.inr y)⟩
  ⟨(h.p.g.comp _ _ _ (h' := q)).up⟩
open Classical in
theorem w828577 [w219439 s R 0] [w219439 s d 0] (i : κ) {p : (κ → ℂ) → ℂ} (h : w704041 ℂ R p) : w523590 w864701 s (v481252 R d i p) 30 := by
  have := (v921748.v376620 (s := s) h).comp
  unfold v481252
  exact w858927 s
theorem w033867 (c : U → V → M → ℂ) [w779472 ℂ s c 0] : w523590 w864701 s (fun v : M → ℂ => of fun u k => c u k ⬝ᵥ v) 30 := w858927 s
theorem w513770 {C : Matrix U V ℂ → Prop} {Q : (v522024 n → Matrix U V ℂ) × (κ → ℂ) → Prop} {S : ((v522024 n × M) ⊕ κ → ℂ) → Prop}
    (c : w671894 (s.v836415 0) C) (q : w671894 (s.v836415 0) Q) (h : w671894 (s.v836415 0) S) : w673381 w864701 s (fun _ (p : (M → ℂ) × (U → V → M → ℂ)) =>
      C (of fun u k => p.2 u k ⬝ᵥ p.1) ∧ ∀ v, S v → Q (fun o => of fun u k => p.2 u k ⬝ᵥ fun μ => v (.inl (o, μ)), v ∘ .inr)) 30 := by
  have := (w673381.v376620 (s := s) c).comp
  have := (w673381.v376620 (s := s) q).comp
  have := (w673381.v376620 (s := s) h).comp
  exact w673381.up inferInstance (by decide)
variable (I : w529675 U n N)
def w189078 (v : Matrix U (Fin N) ℂ) : Prop := ¬(v.submatrix I.β id).det = 0 ∧ ∃ X : Matrix (Fin N) (Fin n) ℂ, v.submatrix I.z id * X = 1
def Qq (p : (v522024 n → Matrix U (Fin N) ℂ) × (w247873 U n → ℂ)) : Prop :=
  (∀ b, ¬((p.1 (.inl b)).submatrix I.β id).det = 0) → ∃ Γ e, w647678 I p.1 p.2 Γ e
theorem w381638 : w671894 (s.v836415 30) (w189078 I) := by
  unfold w189078
  exact K.w402775 s 30
theorem w149542 : w671894 (s.v836415 36) (Qq I) := by
  have : w673381 w864701 s (fun _ (p : (v522024 n → Matrix U (Fin N) ℂ) × (Option (Fin n) → Matrix U U ℂ) × Matrix (Fin n) (Fin n) ℂ) =>
      ∃ Γ e, w703694 I p.1 p.2.1 p.2.2 Γ e) 30 := by
    unfold w703694
    exact w673381.up inferInstance (by decide)
  have : w673381 w864701 s (fun _ (p : (v522024 n → Matrix U (Fin N) ℂ) × (w247873 U n → ℂ)) => ∃ Γ e, w647678 I p.1 p.2 Γ e) 32 :=
    (this.comp _ (fun p : (v522024 n → Matrix U (Fin N) ℂ) × (w247873 U n → ℂ) =>
      (p.1, fun o => of fun u v => p.2 (.inl (o, u, v)), of fun b i => p.2 (.inr (b, i)))) _).up (by decide)
  unfold Qq
  exact w946645 s 36
theorem w287450 : w523590 w864701 s (fun v : Matrix U (Fin N) ℂ => v * (v.submatrix I.β id)⁻¹) 30 := w858927 s
theorem w302722 (p q : Fin n → U) : w523590 w864701 s (fun v : Matrix U (Fin N) ℂ =>
    of fun j k => ∑ i, (v (p i) k * v (q i) j - v (p i) j * v (q i) k)) 30 := w858927 s
theorem w576724 : w523590 w864701 s (fun p : w427199 N ℂ × w427199 N ℂ × w427199 N ℂ => p.1 + p.2.1 * p.2.2 + p.2.2ᵀ * p.2.1) 30 := w858927 s
theorem w010311 : w523590 w864701 s (fun c : Fin N → w427199 N ℂ => (of fun i j => (c i * c j).trace)⁻¹) 30 := w858927 s
theorem w530833 (u v : U) (i : κ) [w219439 s R 0] [w219439 s d 0] {q : (κ → ℂ) → ℂ} (h : w704041 ℂ R q) :
    w523590 w864701 s (fun p : (Matrix U U ℂ × Matrix U (Fin N) ℂ × w427199 N ℂ) × (κ → ℂ) =>
      (p.1.1 * p.1.2.1 * p.1.2.2 * (p.1.1 * p.1.2.1)ᵀ) u v * (p.2 i * q p.2) ^ d) 30 := by
  have := (v921748.v376620 (s := s) h).comp
  exact w858927 s
theorem w060367 (p : Fin n → κ) (i : κ) : w523590 w864701 s (fun y : κ → ℂ => fun b => y (p b) / y i) 30 := w858927 s
end

section
variable {F : ℕ → ℕ} (H : w947202 F) {T : w534253} {m : T.w558391} {n N R : ℕ} (a : w688233 m n) {x ξ : T.X} {ε : T.F →+* ℂ} {g : T.G} {π : T.F →+* T.F}
  {U V κ : Type} [Fintype U] [Fintype V] [Fintype κ]
theorem w583320 (h : Fintype.card κ ≤ R) : v811181 ℂ (κ → ℂ) ≤ R := ((Fintype.card_prod κ Unit).trans (mul_one _)).trans_le h
theorem v989661 (b : w524132 R) {k : ℕ} (h : k ≤ R) (i : ℕ) : w219439 (w975141 ((w601798 H.g b).w774495 i)) k 0 := ⟨h.trans ((w601798 H.g b).up (Nat.zero_le i))⟩
theorem v551004 (b : w524132 R) (k i : ℕ) {j : ℕ} [w219439 (w975141 ((w601798 H.g b).w774495 0)) k j] (l : j ≤ 9 := by decide) :
    w219439 (w975141 ((w601798 H.g b).w774495 (i + 1))) k 0 := ⟨((o097893 (w975141 ((w601798 H.g b).w774495 0)) k 9 l).trans (H.g.le R)).trans ((w601798 H.g b).up (Nat.le_add_left 1 i))⟩
theorem w161593 {B : Subgroup T.G} (c : κ → w340002) {f : κ → T.F} {v : κ → ℂ} (h : ∀ i, Val B x (f i) (v i)) :
    Val B x (∑ i, w286230 T (c i) * f i) ((fun i => (c i : ℂ)) ⬝ᵥ v) := v082918 _ fun i => w110081 (w229157 _) (h i)
include H in
open Classical in
theorem spec (h0 : v132643 m R) (gp : w997872 ξ ε) (hx : a.w231743 x) (pb : w497977 g π) (w165243 : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c)
    {p : (m.κ → ℂ) → ℂ} (hp : w704041 ℂ R p) (w692714 : ∀ x, T.ev x (m.J a.I) = p (w594299 m x)) (w986635 : w436018 ℂ R (w594299 m x))
    (r1 : w816339 ℂ R (w594299 m ξ) (w594299 m ξ)) (w510753 : w816339 ℂ R (w594299 m ξ) (w594299 m (g • ξ))) (w441057 : Fintype.card U ≤ R) (w246706 : Fintype.card V ≤ R)
    (w380176 : Fintype.card κ ≤ R) {j₀ : Matrix U V T.F} (w628036 : ∀ u v, w878349 R m a (fun _ => True) (j₀ u v)) {k : κ → T.F}
    (rk : w816339 ℂ R (w594299 m ξ) (ε ∘ k)) {C : Matrix U V ℂ → Prop} {Q : (v522024 n → Matrix U V ℂ) × (κ → ℂ) → Prop} (w849597 : w671894 R C) (w926911 : w671894 R Q)
    (hC : ∀ v : Matrix U V ℂ, (∀ u i, Val ⊥ x (j₀ u i) (v u i)) → C v)
    (hQ : ∀ x (w : v522024 n → Matrix U V ℂ) k', (∀ o u i, Val ⊥ x (v023515 π a.d o (j₀ u i)) (w o u i)) → (∀ i, Val ⊥ x (k i) (k' i)) → Q (w, k')) :
    ∃ j : Matrix U V T.F, (∃ v : Matrix U V ℂ, (∀ u i, Val m.Γ x (j u i) (v u i)) ∧ C v) ∧
      Q (fun o => (j.map (v023515 π a.d o)).map ε, ε ∘ k) ∧ w816339 ℂ (F^[17] R) (w594299 m ξ) (j.map ε) := by
  have b := h0.1
  have u0 := fun i => (w601798 H.g b).up (Nat.zero_le i)
  have := fun i => H.w296653.w975141 ((w601798 H.g b).w774495 i)
  have := v989661 H b h0.2.1
  have := v989661 H b h0.2.2.2.1
  have := v989661 H b h0.2.2.2.2.1
  have := v989661 H b (a.hn.trans_le h0.2.2.2.1)
  have := v989661 H b le_rfl
  have := v989661 H b w441057
  have := v989661 H b w246706
  have := v989661 H b w380176
  have w830720 := fun i => v551004 H b (Fintype.card (v174850 m.κ R (T.k * (T.n + 1) + 2))) i
  have w357546 := have := v551004 H b (T.k * (T.n + 1) + 2) 0; w828577 (w975141 ((w601798 H.g b).w774495 (0 + 1))) (d := T.k * (T.n + 1) + 2) (a.I 0) hp
  obtain ⟨φ, v1, v2⟩ := w935510 a hx R w692714
  choose c hc using fun u i => v2 _ (w628036 u i)
  have w856232 : a.w231743 ξ := one_smul T.G ξ ▸ w468010 a gp.1 hx 1
  have w087246 := v510590 H b 1 w357546 (w583320 h0.2.1) (w504751 r1 (u0 _))
  have w105579 := v510590 H b 1 w357546 (w583320 h0.2.1) (w504751 w510753 (u0 _))
  have w273546 := w822039 H b 1 w357546 fun j => w060607.w758391 (w986635 j) (u0 _)
  rw [← funext fun μ => w415272 (gp.2 _) (P.v584202 (v1 ξ w856232 μ))] at w087246
  rw [← funext fun μ => w415272 (gp.2 _) ((w165243 _ _ _).2 (P.v584202 (v1 _ (w468010 a gp.1 hx g) μ)))] at w105579
  generalize v481252 R (T.k * (T.n + 1) + 2) (a.I 0) p = mv at *
  obtain ⟨S, w750049, w108701, w743629⟩ := H.w344057 T m _ (w249396 h0 (u0 7)) ξ ε gp _ (Sum.elim (fun o : v522024 n × _ => v023515 π a.d o.1 (φ o.2)) k)
    (((o097893 (w975141 ((w601798 H.g b).w774495 (0 + 1))) _ 9).trans (w020604 H b 1 9)).trans (w601798 H.g b).up) (w230881.2 (by
      rintro (⟨(_ | _) | i, μ⟩ | i)
      exacts [w504751 (w230881.1 w087246 μ) (w601798 H.g b).up, w504751 (w230881.1 w105579 μ) (w601798 H.g b).up, w504751 (H.w293067 T m _ (w249396 h0 (u0 _)) ξ ε gp n a i _ w856232
        (w230881.1 w087246 μ)) ((w601798 H.g b).v639272 6).ge, w504751 (w230881.1 rk i) (u0 _)]))
  have D := w513770 (w975141 ((w601798 H.g b).w774495 (7 + 1))) (K.P.w377051 w849597 (u0 _)) (K.P.w377051 w926911 (u0 _)) (K.P.w377051 w750049 ((w601798 H.g b).v639272 7).ge)
  obtain ⟨y, ⟨w223984, y2⟩, ry⟩ := (H.wi _ _ _ ((w975141 ((w601798 H.g b).w774495 8)).w774495 30) (w219439.v153197 D.c).le (w219439.r D.c).le _ D.h () (mv (w594299 m x))
    (fun u i μ => (c u i μ : ℂ)) ⟨hC _ fun u i => hc u i ▸ w161593 _ fun μ => P.v584202 (v1 x hx μ), fun v w573381 => by
      obtain ⟨x', h⟩ := w743629 v w573381
      refine hQ x' _ _ (fun o u i => ?_) fun i => h (.inr i)
      rw [hc, w699750 a pb]
      exact w161593 _ fun μ => h (.inl (o, μ))⟩).1
  have ay : w436018 ℂ ((w601798 H.g b).v836415 (8 + 4)) y := fun j => w060607.w758391 (H.w575353.1 _ _ _ ((w975141 ((w601798 H.g b).w774495 8)).w774495 32)
    ((w219439.v153197 D.c).le.trans (w060607.w894628 (by omega) _)) ((w219439.r D.c).le.trans (w060607.w894628 (by omega) _)) _ y
    (fun j => w060607.w758391 (w273546 j) (((w601798 H.g b).up (j := 8)).trans (w060607.w214441 32 _))) ry j) (w020604 H b 8 33)
  obtain ⟨c', rfl⟩ : ∃ c' : U → V → _ → w340002, y = fun u i μ => (c' u i μ : ℂ) := ⟨fun u i μ => ⟨y u i μ, mem_algebraicClosure_iff.2
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((ay (u, i, μ, ())).imp fun _ h => ⟨h.1, h.2.2.2⟩))⟩, rfl⟩
  have e : ∀ o, ((of fun u i => ∑ μ, w286230 T (c' u i μ) * φ μ).map (v023515 π a.d o)).map ε =
      of fun u i => (fun μ => (c' u i μ : ℂ)) ⬝ᵥ fun μ => ε (v023515 π a.d o (φ μ)) := fun o => Matrix.ext fun u i =>
    (congrArg ε (w699750 a pb o _ _)).trans (w415272 (gp.2 _) (w161593 _ fun _ => gp.2 _))
  refine ⟨_, ⟨_, fun u i => w161593 _ (v1 x hx), w223984⟩, funext e ▸ y2 _ w108701, ?_⟩
  have : w779472 ℂ (w975141 ((w601798 H.g b).w774495 (11 + 1))) (fun u i μ => (c' u i μ : ℂ)) 0 := ⟨ay⟩
  have := v510590 H b (11 + 1) (w033867 _ fun u i μ => (c' u i μ : ℂ)) (w583320 h0.2.1) (w504751 w087246 ((w601798 H.g b).up (i := 1 + 5)))
  exact (congrArg _ (e (.inl false))).mpr this

theorem v467982 {I : w529675 U n N} {A : Type} [Field A] (i : T.F →+* A) {w : v522024 n → Matrix U (Fin N) T.F} {k : w247873 U n → T.F}
    {w' : v522024 n → Matrix U (Fin N) ℂ} {k' : w247873 U n → ℂ} (hw : ∀ o u i, Val ⊥ x (w o u i) (w' o u i)) (hk : ∀ i, Val ⊥ x (k i) (k' i))
    (d : ∀ b, ¬((w' (.inl b)).submatrix I.β id).det = 0)
    (h : (∀ b, ¬(((w (.inl b)).map i).submatrix I.β id).det = 0) → ∃ Γ e, w647678 I (fun o => (w o).map i) (i ∘ k) Γ e) :
    (∃ Γ e, w647678 I w' k' Γ e) ∧ ∃ (Γ : Fin n → w427199 N (w140278 T ⊥ x)) (e Z : w427199 N (w140278 T ⊥ x)),
      w647678 I w k (fun i => (Γ i).map (↑)) (e.map (↑)) ∧ Z.map (↑) * (w (.inl false)).submatrix I.β id = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w₀ : v522024 n → Matrix U (Fin N) (w140278 T ⊥ x), w = fun o => (w₀ o).map (w140278 T ⊥ x).subtype :=
    ⟨fun o u i => ⟨_, _, hw o u i⟩, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k₀ : w247873 U n → w140278 T ⊥ x, k = (w140278 T ⊥ x).subtype ∘ k₀ := ⟨fun i => ⟨_, _, hk i⟩, rfl⟩
  obtain rfl : w' = fun o => (w o).map (w830891 T ⊥ x) := funext fun o => Matrix.ext fun u i => w415272 (hw o u i) (w627368 _)
  obtain rfl : k' = w830891 T ⊥ x ∘ k := funext fun i => w415272 (hk i) (w627368 _)
  have u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det := fun b =>
    have z := ((w830891 T ⊥ x).map_det ((w (.inl b)).submatrix I.β id)).trans_ne (d b)
    .of_mul_eq_one ⟨_, _, w268678 (w627368 _) z⟩ (Subtype.ext (mul_inv_cancel₀ fun e => z (by
      rw [show ((w (.inl b)).submatrix I.β id).det = 0 from Subtype.ext e, map_zero])))
  obtain ⟨Γ, e, E⟩ := v105279 (i.comp (w140278 T ⊥ x).subtype) (i.injective.comp Subtype.val_injective) u (h fun b =>
    ((i.comp (w140278 T ⊥ x).subtype).map_det ((w (.inl b)).submatrix I.β id)).symm.trans_ne ((u b).map _).ne_zero)
  exact ⟨⟨_, _, E.map _⟩, Γ, e, _, E.map (w140278 T ⊥ x).subtype, (Matrix.map_mul (f := (w140278 T ⊥ x).subtype)).symm.trans
    ((congrArg (·.map (w140278 T ⊥ x).subtype) (nonsing_inv_mul _ (u false))).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
theorem w051640 (h : a.w231743 x) (b : Fin n) : Val m.Γ x (a.t b) (w594299 m x (a.I (b.cast a.hn).succ) / w594299 m x (a.I 0)) :=
  have z := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨1, _, P.w053239 _, _, P.w053239 _, m.w617143 _, m.w617143 _, z, by rw [(a.ht b).1, div_mul_cancel₀ _ (w990099 z)], div_mul_cancel₀ _ z⟩
theorem w831480 (h : v893965 ξ) : ∃ ε, w997872 ξ ε := by
  have l : ∀ f, f ∈ w140278 T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.w101846 _).1 ⟨f, rfl⟩
    obtain rfl | z := eq_or_ne q 0
    · rw [map_zero, div_zero, map_eq_zero] at e
      exact e ▸ zero_mem _
    have y := (map_ne_zero_iff _ h).2 z
    exact ⟨_, j, p, w639665 _, q, w639665 _, dp, dq, y, by rw [e, div_mul_cancel₀ _ (w990099 y)], div_mul_cancel₀ _ y⟩
  exact ⟨(w830891 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ l), h, fun f => w627368 ⟨f, l f⟩⟩
theorem w229669 {A : Type} [CommRing A] (b : 1 ≤ R) (ν : κ →₀ ℕ) (z : ℤ) (l : ν.sum (fun _ => id) ≤ 1) (h : |z| ≤ 1) :
    v071449 R (MvPolynomial.monomial ν (z : A)) := by
  classical
  have c : ∀ z : ℤ, |z| ≤ 1 → w123946 R (z : A) := fun z h => ⟨_, Polynomial.X_sub_C_ne_zero z,
    (Polynomial.natDegree_X_sub_C_le _).trans b, fun i => le_trans (by
      rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, h, -eq_intCast]) (Nat.one_le_cast.2 b), by simp⟩
  refine ⟨((MvPolynomial.totalDegree_monomial_le _ _).trans l).trans b, fun ν' => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [c z h, Int.cast_zero (R := A) ▸ c 0 (by simp)]
theorem w495196 (b : 1 ≤ R) (i : m.κ) : v785579 m R (m.z i) := by
  refine ⟨_, Polynomial.monic_X_sub_C (m.z i), (Polynomial.natDegree_X_sub_C_le _).trans b, fun k => ?_, by simp⟩
  rcases k with _ | _ | k
  · refine ⟨_, w229669 b (.single i 1) (-1) (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, map_intCast]
    simp
  · refine ⟨_, w229669 b 0 1 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp
  · refine ⟨_, w229669 b 0 0 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp [Polynomial.coeff_X]
theorem w387752 : ∀ w : List (Fin n), w.length ≤ 3 → ∀ b, ∃ u : w689164 n, v489123 u = w ∧ u.2 = b
  | [], _, b => ⟨(![none, none, none], b), by simp [v489123], rfl⟩
  | [i], _, b => ⟨(![some i, none, none], b), by simp [v489123], rfl⟩
  | [i, j], _, b => ⟨(![some i, some j, none], b), by simp [v489123], rfl⟩
  | [i, j, k], _, b => ⟨(![some i, some j, some k], b), by simp [v489123], rfl⟩
  | _ :: _ :: _ :: _ :: _, h, _ => by simp only [List.length_cons] at h; omega
theorem w645732 (b : Fin n) : v489123 (fun _ => none, b) = [] := by simp [v489123]
theorem w515110 {A : Type} [CommRing A] (Q : w544874 A N n) {j : Matrix (w689164 n) (Fin N) A} (z : ∀ b, Q.l b = j (fun _ => none, b))
    (h : ∀ i u u', v489123 u' = i :: v489123 u ∧ u'.2 = u.2 → (j * Q.Γ i + j.map (Q.d i)) u = j u') (u : w689164 n) : Q.w324956 (v489123 u) u.2 = j u := by
  induction e : v489123 u generalizing u with
  | nil =>
    refine (z _).trans (congrArg j (Prod.ext (funext fun i => ?_) rfl))
    cases q : u.1 i with
    | none => rfl
    | some k => exact absurd (e ▸ show k ∈ v489123 u from List.mem_filterMap.2 ⟨some k, List.mem_ofFn.2 ⟨i, q⟩, rfl⟩) List.not_mem_nil
  | cons i w ih =>
    have l : (v489123 u).length ≤ 3 := (List.length_filterMap_le _ _).trans_eq List.length_ofFn
    obtain ⟨u', rfl, p⟩ := w387752 w (by rw [e, List.length_cons] at l; omega) u.2
    rw [← h i u' u ⟨e, p.symm⟩, ← p]
    exact (congrArg (fun r => Q.d i ∘ r + r ᵥ* Q.Γ i) (ih u' rfl)).trans (add_comm _ _)
theorem w526921 {A : Type} [CommRing A] (σ : A →+* A) {Z B Γ : w427199 N A} (z : Z * B = 1) (b : B.map σ = B) (h : (B * Γ).map σ = B * Γ) :
    Γ.map σ = Γ := by
  rw [Matrix.map_mul, b] at h
  exact (IsUnit.of_mul_eq_one_right _ z).mul_left_cancel h
end
end w399838.C.J
