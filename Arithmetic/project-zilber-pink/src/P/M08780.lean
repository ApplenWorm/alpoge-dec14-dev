import P.M53712

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset w581521.L
open w933418 (v088177)
variable {A A' B R : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing R] {N n : ℕ} {ι κ κ' : Type}
  (d : Derivation ℤ B B)

theorem w130238 [Fintype κ] (S : Matrix ι κ B) (T : Matrix κ κ' B) : (S * T).map d = S.map d * T + S * T.map d := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring
theorem w001686 (S T : Matrix ι κ B) : (S + T).map d = S.map d + T.map d := Matrix.map_add _ (map_add d) _ _
theorem w241057 {σ : Type} [Fintype σ] (a : σ → B) (S : σ → Matrix ι κ B) :
    (∑ j, a j • S j).map d = ∑ j, d (a j) • S j + ∑ j, a j • (S j).map d := by
  ext p q
  simp only [map_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring
theorem w850367 (L : w148367 N) (x : w295602 N B) : (ad L B x).map d = ad L B (d ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply, mul_comm]
theorem w527832 (s : v088177) : (w454723 s B).map d = 0 := by rw [w454723, diagonal_map (map_zero d)]; simp
theorem w705048 [Fintype ι] (r : ι → B) (T : Matrix ι κ B) : d ∘ (r ᵥ* T) = (d ∘ r) ᵥ* T + r ᵥ* T.map d :=
  congrFun (w130238 d (of fun _ : Unit => r) T) ()
variable {d} {φ : A →+* B}
theorem w745825 {P : w544874 A N n} (h : P.w686899 φ d) (S : Matrix ι κ A) :
    (S.map φ).map d = ∑ j, d (φ (P.t j)) • (S.map (P.d j)).map φ := Matrix.ext fun p q => (h _).trans (by simp [Matrix.sum_apply])
theorem w369883 {s : v088177} (u : IsUnit (2 : R)) {a b : Fin 3} (h : a < b) {x : R} (e : (((b : ℕ) : R) - (a : ℕ)) * x = 0) : x = 0 := by
  refine (IsUnit.mul_right_eq_zero ?_).1 e
  fin_cases a <;> fin_cases b <;> simp at h <;> norm_num [u]
theorem w630098 {s : v088177} {P : w544874 A s.N n} {g : w427199 s.N B} (h : w452882 P φ g) : ad s.L B (g *ᵥ (φ ∘ P.h)) = w454723 s B :=
  h.1.mul_right_cancel ((h.2.1 _).symm.trans h.2.2)

theorem v124797 : w911734 := fun s A B _ _ P φ ok un g gi => by
  obtain ⟨G, rfl⟩ := gi.1
  refine ⟨fun d h => ?_, fun d d' a a' ⟨h, e⟩ ⟨h', e'⟩ cm => w046210 un.2 (G.isUnit.mul_right_cancel ?_), fun d a h j => ?_⟩
  · have k : ∀ x, ad s.L B ((G.1.map d + G.1 * P.v748064 φ d) *ᵥ x) * G.1 = (G.1.map d + G.1 * P.v748064 φ d) * P.ad φ x -
        ad s.L B (G.1 *ᵥ x) * (G.1.map d + G.1 * P.v748064 φ d) := fun x => by
      have e1 : ∀ j, P.v748064 φ d * (P.c j).map φ - (P.c j).map φ * P.v748064 φ d =
          ((P.c j).map φ).map d + P.ad φ (P.v748064 φ d *ᵥ Pi.single j 1) := fun j => by
        rw [w745825 h, w544874.v748064, Matrix.sum_mul, Matrix.mul_sum, sum_mulVec, w544874.ad, w423593, map_sum, ← sum_sub_distrib,
          ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have := congrArg φ.mapMatrix (ok.w107538 i j)
        rw [map_sub, map_mul, map_mul, map_add] at this
        rw [smul_mulVec, map_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_add, mulVec_single_one]
        exact congrArg _ (this.trans (congrArg _ (w100215 φ _ _)))
      rw [pi_eq_sum_univ' x]
      simp only [w544874.ad, w423593, mulVec_sum, mulVec_smul, w963047, w758509, map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, ← sum_sub_distrib, ← smul_sub]
      refine sum_congr rfl fun j _ => congrArg _ ?_
      have e2 := gi.2.1 (Pi.single j 1)
      have w694113 := gi.2.1 (P.v748064 φ d *ᵥ Pi.single j 1)
      rw [w544874.ad, w133153] at e2
      have w033666 := congrArg (·.map d) e2
      simp only [w130238, w850367] at w033666
      rw [show d ∘ (G.1 *ᵥ Pi.single j 1) = G.1.map d *ᵥ Pi.single j 1 by simp only [mulVec_single_one]; rfl] at w033666
      rw [← w423593, w133153, add_mulVec, ← mulVec_mulVec, w512220]
      linear_combination (norm := noncomm_ring) -w033666 - w694113 - G.1 * e1 j - e2 * P.v748064 φ d
    obtain ⟨a, e⟩ := v668078 un.2 (δ := (G.1.map d + G.1 * P.v748064 φ d) * G⁻¹.1) fun x => G.isUnit.mul_right_cancel (by
      have := gi.2.1 (G⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
      rw [← mulVec_mulVec, k, mulVec_mulVec, Units.mul_inv, one_mulVec, sub_mul, mul_assoc _ _ G.1, ← this]
      simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one])
    replace e := (Units.mul_inv_eq_iff_eq_mul _).1 e
    exact ⟨a, ⟨h, e⟩, fun a' p => w046210 un.2 (G.isUnit.mul_right_cancel (p.2.symm.trans e))⟩
  · have e1 := congrArg (·.map d') e
    have e2 := congrArg (·.map d) e'
    simp only [w001686, w130238, w850367] at e1 e2
    have w694113 : (G.1.map d').map d = (G.1.map d).map d' := Matrix.ext fun _ _ => cm _
    have w033666 : (P.v748064 φ d').map d - (P.v748064 φ d).map d' = P.v748064 φ d * P.v748064 φ d' - P.v748064 φ d' * P.v748064 φ d := by
      have i : ∀ i j, ((P.Γ j).map (P.d i)).map φ = ((P.Γ i).map (P.d j)).map φ +
          ((P.Γ i).map φ * (P.Γ j).map φ - (P.Γ j).map φ * (P.Γ i).map φ) := fun i j => by
        have := congrArg φ.mapMatrix (ok.w642268 i j)
        rw [map_sub, map_sub, map_mul, map_mul] at this
        exact eq_add_of_sub_eq' this
      simp only [w544874.v748064, w241057, cm, add_sub_add_left_eq_sub, fun j => w745825 h (P.Γ j), fun j => w745825 h' (P.Γ j),
        smul_sum, smul_smul, sum_mul_sum,
        smul_mul_smul_comm]
      rw [sum_comm, sum_comm (f := fun j i => (d' (φ (P.t j)) * d (φ (P.t i))) • (_ * _)), ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => by rw [i p r, mul_comm (d' _)]; module
    rw [w550753, w343292]
    linear_combination (norm := noncomm_ring) e1 - e2 + w694113 + G.1 * w033666 + e * P.v748064 φ d' - e' * P.v748064 φ d -
      ad s.L B a' * e + ad s.L B a * e'
  · have hh := w630098 gi
    obtain ⟨l, hl⟩ : ∃ l, P.l.map φ = l * G.1 := ⟨P.l.map φ * G⁻¹.1, by rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]⟩
    have e1 : l * w454723 s B = -l := by
      have := congrArg (fun M : Matrix _ _ A => (M.map φ * G⁻¹.1 : Matrix (Fin s.m) _ B)) ok.w779923.2
      simp only [Matrix.map_mul, w100215, Matrix.map_neg _ (map_neg φ), hl, Matrix.neg_mul] at this
      rwa [Matrix.mul_assoc l, show G.1 * v654344 _ _ = _ from gi.2.2, Matrix.mul_assoc l, Matrix.mul_assoc l, Units.mul_inv,
        Units.mul_inv_cancel_right, Matrix.mul_one] at this
    have e2 : w454723 s B *ᵥ G.1 *ᵥ (φ ∘ P.h) = 0 := (un.1.smul_eq_zero).1 (by
      rw [two_smul, ← hh]; exact add_eq_zero_iff_eq_neg.2 (w605519 _ _))
    have w694113 : ∀ i, l *ᵥ a i = fun b => -d i (φ (P.t b)) := fun i => by
      have p := congrArg (·.map (d i) *ᵥ G.1 *ᵥ (φ ∘ P.h)) e1
      simp only [w130238, w527832, Matrix.mul_zero, add_zero, ← mulVec_mulVec, e2, mulVec_zero,
        Matrix.map_neg _ (map_neg (d i)), neg_mulVec, zero_eq_neg] at p
      have r : ((P.l.map φ).map (d i) + P.l.map φ * P.v748064 φ (d i)) *ᵥ (φ ∘ P.h) = l *ᵥ a i := by
        rw [hl, w130238, add_assoc, Matrix.mul_assoc, ← Matrix.mul_add, (h i).2, add_mulVec, ← mulVec_mulVec, p, zero_add,
          ← mulVec_mulVec, ← mulVec_mulVec, w605519, hh, mulVec_neg, mulVec_mulVec, e1, neg_mulVec, neg_neg]
      have k : ∀ j b, (((P.l.map (P.d j)).map φ + P.l.map φ * (P.Γ j).map φ) *ᵥ (φ ∘ P.h)) b = if j = b then -1 else 0 := fun j b => by
        rw [← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), ← w101144]
        exact (congrArg φ (ok.w076561 j b)).trans (by split_ifs <;> simp)
      rw [← r, w745825 (h i).1, w544874.v748064, Matrix.mul_sum, ← sum_add_distrib, sum_mulVec]
      funext b
      simp only [Matrix.mul_smul, ← smul_add, smul_mulVec, Finset.sum_apply, Pi.smul_apply, k]
      simp
    suffices w033666 : (of fun i j => a i (s.low j).1) * (of fun j b => -l b (s.low j).1) = of fun i j => d i (φ (P.t j)) by
      rw [← w033666, det_mul] at j; exact isUnit_of_mul_isUnit_left j
    refine Matrix.ext fun i b => Eq.trans ?_ (neg_eq_iff_eq_neg.2 (congrFun (w694113 i) b))
    rw [mul_apply, mulVec, dotProduct, ← sum_neg_distrib]
    refine Fintype.sum_of_injective (fun j => (s.low j).1) (Subtype.val_injective.comp s.low.injective) _ _
      (fun k m => ?_) fun j => by simp [mul_comm]
    have := congrFun (congrFun e1 b) k
    rw [w454723, mul_diagonal, Matrix.neg_apply] at this
    rw [w369883 (s := s) un.1 (a := 0) (b := s.w k) (Fin.pos_iff_ne_zero.2 fun z => m ⟨s.low.symm ⟨k, z⟩, by simp⟩) (x := l b k)
      (by rw [Fin.val_zero, Nat.cast_zero]; linear_combination this), zero_mul, neg_zero]

theorem w983160 : w870865 := fun s A A' B R _ _ _ _ P P' φ φ' D c β g g' un m gi w385765 => by
  have e : g' * c.map β * g⁻¹ * g = g' * c.map β := nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 gi.1)
  generalize g' * c.map β * g⁻¹ = G at e
  have l : ∀ x, c.map β * P.ad (β.comp φ) x = P'.ad (β.comp φ') (c.map β *ᵥ x) * c.map β := w410337 m.lie.2 β
  have li : ∀ x, G * ad s.L R x = ad s.L R (G *ᵥ x) * G := fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 gi.1 x
    refine gi.1.mul_right_cancel ?_
    rw [mul_assoc, ← gi.2.1, ← mul_assoc, mulVec_mulVec, mul_assoc _ G, e, mul_assoc, l, ← mul_assoc, w385765.2.1, mulVec_mulVec,
      mul_assoc]
  refine ⟨?_, fun x => (one_smul _ _).trans (li x), fun d a a' h h' k => gi.1.mul_right_cancel ?_⟩
  · have f := congrArg (fun x => g' *ᵥ (β ∘ x)) m.w392085
    simp only [w101144, w544874.ad, w100215, mulVec_mulVec] at f
    replace f : (g' * P'.ad (β.comp φ') (β.comp φ' ∘ P'.h)) *ᵥ _ = _ := f
    rw [w385765.2.2, ← mulVec_mulVec] at f
    have p := li (g *ᵥ (β.comp φ ∘ P.h))
    rw [w630098 gi, mulVec_mulVec, e, ← mulVec_mulVec, show c.map β *ᵥ (β.comp φ ∘ P.h) = β.comp φ' ∘ P'.h +
      β ∘ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) from (w101144 β c _).symm.trans (funext fun i =>
        ((map_add β _ _).symm.trans (congrArg β (add_sub_cancel _ _))).symm), mulVec_add, w512220,
      w630098 w385765] at p
    generalize g' *ᵥ (β ∘ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h)) = v at f p
    have z : ∀ a, s.w a < 2 → v a = 0 := fun a t => w369883 (s := s) un.1 t (by
      have := congrFun f a
      rw [w454723, mulVec_diagonal] at this
      rw [Fin.val_two, Nat.cast_two]; linear_combination -this)
    have st : ∀ a b, s.w a < s.w b → (∀ k, s.w k < s.w a → G k b = 0) → G a b = 0 := fun a b t ih => w369883 (s := s) un.1 t (by
      have := congrFun (congrFun p a) b
      rw [add_mul, Matrix.add_apply, w454723, mul_diagonal, diagonal_mul, mul_apply, sum_eq_zero fun k _ => ?_] at this
      · linear_combination this
      by_cases r : s.w k < s.w a
      · rw [ih k r, mul_zero]
      · refine mul_eq_zero_of_left ((Matrix.sum_apply _ _ _ _).trans (sum_eq_zero fun i _ => ?_)) _
        by_cases o : s.L.c i a k = 0
        · simp [o]
        · have := s.w779923 i k a o
          simp [z i (by omega)])
    exact fun a b t => st a b t fun k r => st k b (r.trans t) fun _ r' => absurd r' (by omega)
  · have e1 := congrArg (·.map d) e
    simp only [w130238] at e1
    have e2 : (c.map β).map d + c.map β * P.v748064 (β.comp φ) d = P'.v748064 (β.comp φ') d * c.map β := by
      have a1 : (c.map β).map d = ∑ j, d (β (φ (P.t j))) • (c.map (D j)).map β :=
        Matrix.ext fun p q => (k _).trans (by simp [Matrix.sum_apply])
      have a2 : P'.v748064 (β.comp φ') d = ∑ j, d (β (φ (P.t j))) • (P'.v748064 φ' (D j)).map β := Matrix.ext fun p q => by
        simp only [w544874.v748064, Matrix.sum_apply, Matrix.smul_apply, map_apply, RingHom.comp_apply, k (φ' _), smul_eq_mul, map_sum,
          map_mul, sum_mul, mul_sum, mul_assoc]
        exact sum_comm
      rw [a1, a2, w544874.v748064, Matrix.mul_sum, Matrix.sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have := congrArg β.mapMatrix (m.flat j)
      rw [map_add, map_mul, map_mul] at this
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact (smul_add _ _ _).symm.trans (congrArg _ this)
    linear_combination (norm := noncomm_ring) e1 - G * h.2 + e * P.v748064 (β.comp φ) d + g' * e2 + h'.2 * c.map β - ad s.L R a' * e

theorem w581994 {P : w544874 A N n} (ok : P.v364617) {D : Fin n → Derivation ℤ B B} (h : ∀ i a, D i (φ a) = φ (P.d i a)) {c : w427199 N B}
    {K : Fin n → w427199 N B} (f : ∀ i, c.map (D i) + c * K i = (P.Γ i).map φ * c) (U : AddSubgroup B)
    (u : ∀ x ∈ U, (∀ a, φ a * x ∈ U) ∧ ∀ i, D i x ∈ U ∧ ∀ p q, x * K i p q ∈ U) (l : ∀ b j, (P.l.map φ * c) b j ∈ U) (i j : Fin N) :
    c i j ∈ U := by
  have : ∀ r : w295602 N A, ∀ j, ((φ ∘ r) ᵥ* c) j ∈ U := fun r => by
    induction (ok.gen.ge trivial : r ∈ _) using Submodule.span_induction with
    | mem r a =>
      obtain ⟨w, b, rfl⟩ := a
      induction w with
      | nil => exact l b
      | cons i w ih =>
        have e : (φ ∘ P.w324956 (i :: w) b) ᵥ* c = D i ∘ ((φ ∘ P.w324956 w b) ᵥ* c) + ((φ ∘ P.w324956 w b) ᵥ* c) ᵥ* K i := by
          rw [w705048, vecMul_vecMul, add_assoc, ← vecMul_add, f, ← vecMul_vecMul, ← add_vecMul]
          exact congrArg (· ᵥ* c) (funext fun k => (map_add φ _ _).trans (congrArg₂ _ (h _ _).symm (φ.map_vecMul _ _ k)))
        exact fun j => e ▸ add_mem ((u _ (ih j)).2 i).1 (U.sum_mem (t := univ) fun k _ => ((u _ (ih k)).2 i).2 k j)
    | zero => exact fun j => by simp [vecMul, dotProduct]
    | add r r' _ _ a b =>
      intro j
      simpa only [Function.comp_def, Pi.add_apply, map_add, vecMul, dotProduct, add_mul,
        sum_add_distrib] using add_mem (a j) (b j)
    | smul z r _ a =>
      intro j
      simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, map_mul, vecMul, dotProduct,
        mul_sum, mul_assoc] using (u _ (a j)).1 z
  simpa [vecMul, dotProduct, Pi.single_apply, apply_ite φ] using this (Pi.single i 1) j

theorem w398810 (a : Fin n → B) (D : Fin n → Derivation ℤ B B) (x : B) : (∑ i, a i • D i) x = ∑ i, a i * D i x :=
  w264436 _ _ x
theorem int : w299484 := fun N n A A' B _ _ _ P P' φ φ' D c J ok w594483 m w513829 => by
  have t : ∀ j b, ∑ i, J i j * D i (φ' (P'.t b)) = if b = j then 1 else 0 := fun j b =>
    (sum_congr rfl fun i _ => mul_comm _ _).trans ((congrFun (congrFun w513829 b) j).trans one_apply)
  have h : ∀ j a, (∑ i, J i j • D i) (φ' a) = φ' (P'.d j a) := fun j a => by
    simp only [w398810, fun i => (m.ext i).2 a, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp [← sum_mul, t]
  have f : ∀ c, P.v838904 φ P' φ' D c → ∀ j, c.map (∑ i, J i j • D i : Derivation ℤ B B) + c * ∑ i, J i j • (P.Γ i).map φ =
      (P'.Γ j).map φ' * c := fun c m j => by
    have a : (P'.Γ j).map φ' = ∑ i, J i j • P'.v748064 φ' (D i) := by
      simp only [w544874.v748064, smul_sum, smul_smul]
      rw [sum_comm]
      simp [← sum_smul, t]
    rw [a, show c.map (∑ i, J i j • D i : Derivation ℤ B B) = ∑ i, J i j • c.map (D i) from Matrix.ext fun p q => by
      rw [map_apply, w398810, Matrix.sum_apply]; rfl]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← m.flat, smul_add, sum_add_distrib]
  have u := (isUnit_iff_isUnit_det _).1 m.lie.1
  refine ⟨fun c' m' => sub_eq_zero.1 (Matrix.ext (w581994 w594483 h (c := c' - c) (K := fun j => ∑ i, J i j • (P.Γ i).map φ)
    (fun j => ?_) ⊥ (by simp) fun b j => ?_)),
    fun S s s' d k i j => ⟨w581994 w594483 h (f c m) S.toAddSubgroup (fun x p => ⟨fun a => S.mul_mem (s' ⟨a, rfl⟩) p, fun i => ⟨?_,
      fun a b => S.mul_mem p ?_⟩⟩) (fun b j => ?_) i j, w581994 ok (fun i => (m.ext i).1) (K := fun i => P'.v748064 φ' (D i))
        (fun i => ?_) S.toAddSubgroup (fun x p => ⟨fun a => S.mul_mem (s ⟨a, rfl⟩) p, fun i => ⟨d i x p,
          fun a b => S.mul_mem p ?_⟩⟩) (fun b j => ?_) i j⟩⟩
  · rw [Matrix.map_sub _ (map_sub _), mul_sub, ← f c m j, ← f c' m' j, sub_mul, add_sub_add_comm]
  · rw [Matrix.mul_sub, m.jac, m'.jac, sub_self]; rfl
  · rw [w398810]; exact S.sum_mem fun l _ => S.mul_mem (k _ _) (d l x p)
  · rw [Matrix.sum_apply]; exact S.sum_mem fun l _ => S.mul_mem (k _ _) (s ⟨_, rfl⟩)
  · rw [m.jac, mul_apply]; exact S.sum_mem fun l _ => S.mul_mem (d _ _ (s' ⟨_, rfl⟩)) (s ⟨_, rfl⟩)
  · have e := w130238 (D i) c⁻¹ c
    have e' := nonsing_inv_mul c u
    rw [e', show (1 : w427199 N B).map (D i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (D i)]] at e
    refine m.lie.1.mul_right_cancel ?_
    linear_combination (norm := noncomm_ring) -e - c⁻¹ * m.flat i + e' * (P.Γ i).map φ - (P.Γ i).map φ * e'
  · rw [w544874.v748064, Matrix.sum_apply]; exact S.sum_mem fun l _ => S.mul_mem (d _ _ (s' ⟨_, rfl⟩)) (s' ⟨_, rfl⟩)
  · rw [← Matrix.one_mul (P.l.map φ), ← mul_eq_one_comm.1 w513829, Matrix.mul_assoc J, ← m.jac, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ u, mul_apply]
    exact S.sum_mem fun l _ => S.mul_mem (k _ _) (s' ⟨_, rfl⟩)

end w581521.w704916.P
