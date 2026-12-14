import P.M29086

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.w618655 w545473

namespace w462424

variable {σ : Type}

theorem w586498 (hL : w450958) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem w721313 (hL : w450958) (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem w248387 (hL : w450958) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem w266155 (hL : w450958) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, w462571, -⟩ := hL σ σ g 0 P 0
  exact w462571 hP k

theorem w524220 {τ : Type} (hL : w450958) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, v992012 1 (F i)) : v992012 n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w217862, -⟩ := hL σ τ 1 1 0 0
  have h := (w217862 t F hF).2
  rw [mul_one] at h
  exact w586498 hL ht h

theorem w988879 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end w462424

open w462424 in
theorem w751087 : w462424 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : v992012 (s + r) (∏ l, v724479 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    w524220 hL Finset.univ _ (by simp) fun l _ => w721313 hL _
  have hd : v992012 (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, w907641 (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    w524220 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [w907641, le_refl, ↓reduceIte]
      exact w721313 hL _
  unfold w698790
  exact w586498 hL (w988879 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (w248387 hL (w266155 hL hc D) (w266155 hL hd _))

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open w439130.V w439130.V.v817492 w439130.V.w618655 w545473

theorem w669847 : w963669 := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs w592256 hra hl hi w890221 hcol w169087
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (w592256 j f q)
  · rcases o with _ | j
    · exact hF _ _ (w890221 f)
    · exact hF _ _ (w169087 j f)

end w439130.w078010

end

namespace w439130.w078010

private theorem w799180 {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem w781939 : w989151 := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [w799180 F N k hk, hE, mul_one]

end w439130.w078010

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

namespace w377626

theorem w939727 {s r : ℕ} {φ γ R : Type} [CommRing R] (P : w308973 s r φ) (c : γ → R)
    (x : w033810 s r φ → R) (z : v295377 s r φ R)
    (hν : ∀ l k, z.ν l k = w021680 c x (w697876 l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    w021680 c x (P.v761929 (w696835 (γ := γ)) j l k) = P.v761929 z j l k := by
  unfold w308973.v761929
  split_ifs <;> simp [w696835, hν]

end w377626

theorem w164940 : w377626 := by
  intro s r φ γ R _ P c x z hν
  refine ⟨w377626.w939727 P c x z hν, fun j => ?_⟩
  rw [w982110, RingHom.map_det]
  congr 1
  ext a b
  simp [w377626.w939727 P c x z hν]

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w545473
open w439130.V.w214750.v126221 (subst)

namespace w666284

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev v485645 : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ w033810 s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem v636734 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem v958932 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem w891166 (c : γ → R) (x : w033810 s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => w021680 c x (v724479 l)) (subst c P) =
      w021680 c x (rename v485645 (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, w021680]
  | add p q hp hq => simp only [v636734, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [v958932, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, w021680, v724479, v485645]

theorem w841189 (c : γ → R) (x : w033810 s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => w021680 c x (v724479 l)) (pderiv (Sum.inr j) (subst c P)) =
      w021680 c x (rename v485645 (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [v636734, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => w021680 c x (v724479 l)) (pderiv (Sum.inr j) (subst c (X v))) =
        w021680 c x (rename v485645 (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, w021680, v724479, v485645, pderiv_X, Pi.single_apply]
    simp only [v958932, map_mul, pderiv_mul, map_add, hp, hX, w891166]

end w666284

open w666284 in
theorem w518843 : w666284 := by
  intro s r φ R _ 𝓛 c x
  simp only [v882934, w200581]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact w841189 c x j (𝓛.ρ i)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w545473
open w439130.V.w214750.v126221 (subst)

namespace w024467

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem w891166 (c : γ → R) (x : w033810 s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = w021680 c x (v724479 (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = w021680 c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (w021680 c x).comp (rename (R := ℤ)
          (Sum.map id (Sum.inl : Fin s ⊕ Fin r → w033810 s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [w021680]) fun i => by
      rcases i with g | l
      · simp [w021680]
      · simp [hw l, v724479, w021680]
  exact RingHom.congr_fun h Q

theorem w521948 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem w021125 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := w521948 c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end w024467

open w024467 in
theorem w160492 : w024467 := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact w891166 c x z.x hx (𝓛.ρ i)
  · simp only [v064536, w165129, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, w021125, w891166 c x z.x hx]

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w545473

namespace w502084

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem w515303 {α : Type} [CommMonoid α] (F : w991129 s r φ → α) (a : w991129 s r φ)
    (n : ℕ) : ∏ x, F x ^ v565515 a n x = F a ^ n := by
  simp [v565515, pow_ite]

theorem w638745 {α : Type} [CommMonoid α] (P : w308973 s r φ) (j : Fin (s + 1)) (f : φ)
    (F : w991129 s r φ → α) :
    ∏ x, F x ^ w763162 P j f x = F (w756120 (P.shape f).real) * ∏ i, F (w815074 j f i) := by
  simp only [w763162, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, w515303]
  rw [Finset.prod_comm]
  simp only [w515303, pow_one]

omit [Fintype φ] in
theorem w024096 (P : w308973 s r φ) (j : Fin (s + 1)) (f : φ) (x : w991129 s r φ) :
    w763162 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : w991129 s r φ, v565515 a 1 x ≤ 1 := fun a => by
    unfold v565515; split_ifs <;> simp
  simp only [w763162, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end w502084

open w502084 in
theorem w712443 : w502084 := by
  intro w257526 w617340 s r D W T θ e t g φ _ _ P 𝓛 w181343 R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * w021680 c x (v022325 P 𝓛 g 0 (w049674 P j f i)) = 0
    simp [v022325, w049674, hk']
  · show w021680 c x (w907641 j f q) = 0
    simp [w907641, not_le.mpr hq]
  set F : w991129 s r φ → R := fun i => w021680 c x (w252402 P 𝓛 i)
  have hE : E * ∏ i, F i ^ v495401 g = 1 := by
    rw [← hden, mul_comm]
    simp [v796865, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := w181343; omega
  have hk : ∀ i, w763162 P j f i ≤ v495401 g := fun i =>
    (w024096 P j f i).trans (by unfold v495401; nlinarith)
  have hfr : ∀ (k : w991129 s r φ → ℕ) a,
      w021680 c x (v022325 P 𝓛 g k a) = w021680 c x a * ∏ i, F i ^ (v495401 g - k i) := by
    intro k a
    simp only [v022325, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (w551600 𝓛 j f).map (w021680 c x)
  set M := (w293657 P 𝓛 j f).map (w021680 c x)
  have w557112 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show w021680 c x (w907641 j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [w907641, hki']
  have w594804 : ∏ i, F i ^ w763162 P j f i = w021680 c x (w405995 (P.shape f).real) * B.det := by
    rw [w638745, w557112]; rfl
  set w := E * ∏ i, F i ^ (v495401 g - w763162 P j f i) with hw
  have hwu : w * (w021680 c x (w405995 (P.shape f).real) * B.det) = 1 := by
    have := w257526 R (w991129 s r φ) F (v495401 g) (w763162 P j f) E 1 hk hE
    rwa [one_mul, w594804] at this
  have w091560 : (w293657 P 𝓛 j f * (w551600 𝓛 j f).adjugate).map (w021680 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (w021680 c x) _
  have hcol : ∀ i, w021680 c x (w453601 P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * w021680 c x (w049674 P j f i) * B.det := by
    intro i
    rw [w453601, map_sub, map_mul, map_mul, map_intCast, map_prod, w557112, ← w091560]
    rfl
  have hY : ∀ i, E * w021680 c x (v022325 P 𝓛 g (w763162 P j f) (w453601 P 𝓛 j f l i)) =
      w * w021680 c x (w453601 P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have w062432 : ∀ i, E * w021680 c x (v022325 P 𝓛 g 0 (w049674 P j f i)) =
      w021680 c x (w049674 P j f i) := by
    intro i
    have := w257526 R (w991129 s r φ) F (v495401 g) 0 E (w021680 c x (w049674 P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have w800938 : M l k = w021680 c x (w405995 (P.shape f).real) * w021680 c x (size (P.shape f).real) ^
      P.σ j k * P.v761929 (w515368 P 𝓛 D W T e t g c x E) j l k := by
    show w021680 c x (w293657 P 𝓛 j f l k) = _
    simp only [w293657, map_mul, map_pow]
    rw [(w617340 s r φ 𝓛.γ R P c x (w515368 P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show w021680 c x (w405995 (P.shape f).real) * w021680 c x (size (P.shape f).real) ^ P.σ j k *
      P.v761929 (w515368 P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (w021680 c x (w405995 (P.shape f).real) *
      (E * w021680 c x (v022325 P 𝓛 g (w763162 P j f) (w453601 P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * w021680 c x (v022325 P 𝓛 g 0 (w049674 P j f i)))) * B i k
  simp only [hY, w062432, hcol, ← w800938]
  have key : ∀ i, (w021680 c x (w405995 (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * w021680 c x (w049674 P j f i) * B.det)) +
      ((P.shape f).e l : R) * w021680 c x (w049674 P j f i)) * B i k =
      w021680 c x (w405995 (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * w021680 c x (w049674 P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end w439130.w078010

end
