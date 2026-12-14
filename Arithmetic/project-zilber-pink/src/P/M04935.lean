import P.M70600
import P.M50284
import P.M75079
import P.M19144
set_option autoImplicit false
noncomputable section
namespace w399838.w814828.w658096
def w236842 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def w265926 {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
open w581521 w581521.w380013 w581521.w438664 w581521.w438664.w795855 w581521.w438664.w668725 w581521.w209888.w119390 w060607 Finset Matrix
open Module (finrank)

open NumberField Height IntermediateField in
theorem w704850 (r : ℕ) : w236842 (fun h : w209888.w766726 => h r) (r + 2) := fun k x B f w858269 h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact w161048 (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have w109557 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg w109557 w858269]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (w914569 (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))

theorem w732190 (n : ℕ) : w236842 (fun h : w511138 => h n) (n * n + n + 4 + (2 * (n + 2) + 3)) := fun k X b fd hX hb => by
  obtain ⟨s, s0, s1, s2⟩ := w704850 n k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, w086941, w575353, r1, r2, w080042⟩ := w322545.w541907 (fun L _ _ => w800825) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, w086941, w575353, r1, r2, fun p v => w080042 p v.ν v.σ v.w173738 v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩

theorem w715275 (d J : ℕ) : w236842 (fun h : w883935 => h d J) ((2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1)) := fun X τ φ P a b e g i j => by
  let m : MonomialOrder (Fin d) := .degLex
  have dg : ∀ {μ ν}, m.toSyn μ < m.toSyn ν → μ.degree ≤ ν.degree := fun k => Finsupp.DegLex.monotone_degree (MonomialOrder.degLex_lt_iff.1 k).le
  have f : ∀ ν, {μ | m.toSyn μ < m.toSyn ν}.Finite := fun ν => (Finsupp.finite_of_degree_le ν.degree).subset fun μ => dg
  have c : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → (f ν).toFinset.card ≤ (J + 1) ^ d := fun ν l => (card_le_card_of_injOn
    (t := Fintype.piFinset fun _ => range (J + 1)) (fun μ i => μ i) (fun μ k => mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2
      ((Finsupp.le_degree i μ).trans ((dg ((f ν).mem_toFinset.1 k)).trans l)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  have u : ∀ {x : ℂ} {k l : ℕ}, k ≤ l → w539048 (X ^ k).exp x → w539048 (X ^ l).exp x := fun l h =>
    h.mono (Real.exp_le_exp.2 (pow_le_pow_right₀ (by linarith) l))
  have lt : ∀ μ ν, m.toSyn μ < m.toSyn ν → (f μ).toFinset.card + 1 ≤ (f ν).toFinset.card := fun μ ν k => card_lt_card
    (Set.Finite.toFinset_ssubset_toFinset.2 ⟨fun _ z => lt_trans z k, fun z => lt_irrefl (m.toSyn μ) (z k)⟩)
  generalize (J + 1) ^ d = M at c ⊢
  have all : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → w539048 (X ^ ((2 * d + 2 * M + 6) * ((f ν).toFinset.card + 1))).exp (φ.coeff ν) := fun ν => by
    induction ν using (InvImage.wf m.toSyn wellFounded_lt).induction with
    | _ ν ih =>
      intro l
      obtain ⟨F, w042989, w459039, w367924⟩ := v791119 (B := (X ^ ((2 * d + 2 * M + 6) * (f ν).toFinset.card + 1)).exp) m ν _ (fun _ => (f ν).mem_toFinset) b g
        (fun l => u (k := 1) (Nat.le_add_left 1 _) (by rw [pow_one]; exact i l)) (fun μ k => have k := (f ν).mem_toFinset.1 k
          u (Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (lt μ ν k))) (ih μ k ((dg k).trans l))) j
      refine u ?_ ((w795855.lead _ F _ w042989 w459039 w367924).mono (v952775 a e (w919638 le_rfl)))
      have := c ν l
      rw [Fintype.card_option, Fintype.card_fin, mul_add_one]
      omega
  exact fun ν l => u (Nat.mul_le_mul_left _ (Nat.succ_le_succ (c ν l))) (all ν l)

section
variable {σ : Type} [Fintype σ] {R n a : ℕ} {P Q : MvPolynomial σ ℚ} (b : w524132 R) (c : Fintype.card σ ≤ R)
include b
omit [Fintype σ] in
theorem w533347 (h : v071449 (w857491^[a] R) P) (k : v071449 (w857491^[a] R) Q) : v071449 (w857491^[4 + a] R) (P + Q) := by
  have := w530893 (s := univ) (f := ![P, Q]) ((K.P.v224196 b (k := 2)).trans (w180749 a R)) fun i _ => by fin_cases i; exacts [h, k]
  rwa [Fin.sum_univ_two, ← Function.iterate_add_apply] at this
include c
theorem w052607 (h : v071449 (w857491^[a] R) P) (k : v071449 (w857491^[a] R) Q) : v071449 (w857491^[8 + a] R) (P * Q) := by
  rw [Function.iterate_add_apply]; exact w234773 (c.trans (w180749 a R)) h k ((K.P.v224196 b).trans (w180749 a R))
theorem w601015 {ι : Type} [Fintype ι] (l : Fintype.card ι ≤ R) {f g : ι → MvPolynomial σ ℚ} (h : ∀ i, v071449 (w857491^[a] R) (f i))
    (k : ∀ i, v071449 (w857491^[a] R) (g i)) : v071449 (w857491^[4 + (8 + a)] R) (∑ i, f i * g i) := by
  rw [Function.iterate_add_apply]; exact w530893 (l.trans (w180749 _ R)) fun i _ => w052607 b c (h i) (k i)
theorem w250485 {l r : ℕ} (H : w692049.w555103 n l) (s : v721114 H.L R) (z : Fin r → σ) (w : List (Fin n × Fin r)) (i j : Fin n) :
    v071449 (w857491^[12 * w.length + 28] R) (v489123 H w (fun r => MvPolynomial.X (R := ℚ) (z r)) i j) := by
  have o := K.P.v224196 b (k := 1)
  have n1 := (Fintype.card_fin n).trans_le s.1
  have u : ∀ {P : MvPolynomial σ ℚ} (k) {l}, v071449 (w857491^[k] R) P → k ≤ l → v071449 (w857491^[l] R) P := fun _ _ h l => w172116 h (w761155 l R)
  have e : ∀ i j, v071449 R ((1 : w427199 n (MvPolynomial σ ℚ)) i j) := fun i j => by
    rw [one_apply]
    split_ifs
    exacts [w907492 (w511838 (c := 1) (by simpa using o) o), by simpa using w907492 (σ := σ) (w031921 (K := ℚ) o)]
  induction w generalizing i j with
  | nil => exact u 0 (e i j) (by omega)
  | cons p w ih =>
    have E : ∀ i j, v071449 R (ad H.L (MvPolynomial σ ℚ) (Pi.single p.1 1) i j) := fun i j => by
      simpa [w559729.w158843, Pi.single_apply] using w907492 (σ := σ) (w511838 (K := ℚ) (s.2 p.1 i j) o)
    have t : Ring.inverse (2 : MvPolynomial σ ℚ) = MvPolynomial.C (((2 : ℤ) : ℚ)⁻¹) := Ring.inverse_unit
      (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero))
    refine u _ (w601015 (a := 12 * w.length + 28) b c n1 (fun j => u 28 ?_ (by omega)) fun i => ih i j) (by rw [List.length_cons]; omega)
    have x := w913296 (K := ℚ) o (z p.2)
    show v071449 _ (w581521.w476069.x H p.1 (MvPolynomial.X (z p.2)) i j)
    rw [w581521.w476069.x, t, sq, sq]
    exact w533347 (a := 24) b (u _ (w533347 (a := 8) b (u 0 (e i j) (by omega)) (w052607 (a := 0) b c x (E i j))) (by omega)) (w052607 (a := 16) b c
      (w052607 (a := 8) b c (u 0 (w907492 (w128281 (w511838 (by simpa using K.P.v224196 b (k := 2)) o))) (by omega)) (w052607 (a := 0) b c x x))
      (u _ (w601015 (a := 0) b c n1 (E i) fun i => E i j) (by omega)))
end

open MvPolynomial in
theorem w893379 (sl : w312445) (ι n : Type) [Fintype ι] [Fintype n] {R : ℕ} (b : w524132 R) (c : Fintype.card ((ι × n × n) ⊕ n) ≤ R)
    (k : IntermediateField ℚ ℂ) (E : ℝ) (L : ι → Matrix n n ℂ) [FiniteDimensional ℚ k] (e : 2 ≤ E) (h : ∀ l i j, w539048 E.exp (L l i j))
    (g : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) :
    ∃ M : Matrix n n ℂ, (∀ i j, M i j ∈ k ∧ w539048 (E ^ A 3 (A 1 R)).exp (M i j)) ∧ (∀ l, L l * M = 0) ∧ ∀ z, (∀ l, L l *ᵥ z = 0) → M *ᵥ z = z := by
  classical
  have o := K.P.v224196 b (k := 1)
  have c' := (Fintype.card_sum).ge.trans c
  have l := w214441 1 R
  have hc := fun (I : Set n) (j : n) => sl (ι × n × n) n (A 1 R)
    (Set.range (fun q : ι × n => ∑ r, X (.inl (q.1, q.2, r)) * X (.inr r)) ∪ (fun i => X (.inr i) - if i = j then 1 else 0) '' I) (w263559 b 1)
    (by omega) (by omega) (by
      rintro _ (⟨q, rfl⟩ | ⟨i, -, rfl⟩)
      · exact w172116 (w601015 (a := 0) b c (by omega) (fun _ => w913296 o _) fun _ => w913296 o _) (w461592 (k := 4 + (8 + 0)) b)
      beta_reduce
      split_ifs
      · rw [sub_eq_add_neg, show (-1 : MvPolynomial ((ι × n × n) ⊕ n) ℚ) = C ((-1 : ℤ) : ℚ) by simp]
        exact w172116 (w533347 (a := 0) b (w913296 o _) (w907492 (w511838 (by simpa using o) o))) (w461592 (k := 4 + 0) b)
      · rw [sub_zero]; exact w913296 (o.trans l) _)
  obtain ⟨I, w774279, w932084⟩ := w897455 (⨅ l, LinearMap.ker (L l).mulVecLin)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at w774279 w932084
  have u : ∀ v v', (∀ l, L l *ᵥ v = 0) → (∀ l, L l *ᵥ v' = 0) → (∀ i ∈ I, v i = v' i) → v = v' := fun v v' a b d =>
    sub_eq_zero.1 (w774279 _ (fun l => by rw [mulVec_sub, a, b, sub_zero]) fun i m => sub_eq_zero.2 (d i m))
  have : ∀ j, ∃ v : n → ℂ, (∀ i, w539048 (E ^ A 3 (A 1 R)).exp (v i)) ∧ (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun j => by
    have q : ∀ v : n → ℂ, (∀ f ∈ Set.range (fun q : ι × n => ∑ r, X (R := ℚ) (.inl (q.1, q.2, r)) * X (.inr r)) ∪
        (fun i => X (.inr i) - if i = j then 1 else 0) '' I, aeval (Sum.elim (fun q : ι × n × n => L q.1 q.2.1 q.2.2) v) f = 0) ↔
          (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun v => by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image]
      simp [funext_iff, mulVec, dotProduct, sub_eq_zero, apply_ite (aeval _)]
    obtain ⟨z, _, -, -, -, w617143, w020316⟩ := hc I j (fun q => L q.1 q.2.1 q.2.2) (.adjoin ℚ (Set.range _)) E
      (IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2.1 q.2.2).v784864)) e
      (fun q => ⟨IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩, h _ _ _⟩) ((w932084 _).imp fun v => (q v).2)
    exact ⟨z, fun i => (w617143 i).2, (q z).1 w020316⟩
  choose v v1 v2 v3 using this
  have m : ∀ l, L l * of (fun i j => v j i) = 0 := fun l => Matrix.ext fun i j => congrFun (v2 j l) i
  refine ⟨of fun i j => v j i, fun i j => ⟨w046201 (fun L _ _ => w800825) k (v1 j i).v784864 fun σ s => congrFun (u _ _ (g σ s _ (v2 j)) (v2 j) fun i m => ?_) i,
    v1 j i⟩, m, fun z a =>
      u _ _ (fun l => by rw [mulVec_mulVec, m, zero_mulVec]) a fun i m => by simp [mulVec, dotProduct, v3 _ i m]⟩
  simp [v3 j i m, apply_ite σ]

theorem w012781 (sl : w312445) (s : w681938) {R₀ : ℕ} (b₀ : w524132 R₀) (w942729 : v721114 s.H.L R₀) : ∃ c ≤ A 15 R₀, ∃ r ≤ A 9 R₀, w265926 (fun h : w102575 => h s) c r := by
  classical
  obtain ⟨c₀, c0, -, w507647⟩ := (w476069.v940478 ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩).w522630 _ _ s.H s.hH.1 R₀ b₀ w942729
  obtain ⟨c₁, -, w072722⟩ := w581521.w476069.w175995 _ _ s.H s.hH.1
  have ok : ∀ c, w581521.w476069.v364617 c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (w072722 ⊤ ℂ ⊤ (ok _)).2
  have w069654 := w263559 b₀ 9
  have w067630 := w263559 w069654 1
  have w211120 := w942729.1.trans (w214441 9 R₀)
  have tb : A 9 R₀ * A 9 R₀ * (A 9 R₀ * A 9 R₀) ≤ A 1 (A 9 R₀) := (v904578 (v904578 le_rfl le_rfl) (v904578 le_rfl le_rfl)).trans (w461592 (k := 2) w069654)
  have w710186 : v721114 s.H.L (A 1 (A 9 R₀)) := ⟨w211120.trans (w214441 _ _), fun i j k => (w942729.2 i j k).trans (Nat.cast_le.2 ((w214441 9 _).trans (w214441 1 _)))⟩
  have a1 : A 3 (A 1 (A 1 (A 9 R₀))) * A 3 (A 1 (A 1 (A 9 R₀))) ≤ A 15 R₀ :=
    ((v904578 le_rfl le_rfl).trans (w461592 (k := 1) (w263559 (w263559 w067630 1) 3))).trans_eq (by simp only [w400815])
  refine ⟨_, a1, c₀, c0, fun k X L Λ q m fd hX hL g f e => ?_⟩
  clear a1
  change c₀ ≤ A 9 R₀ at c0
  generalize A 9 R₀ = S at *
  have t1 : 4 * (S * S) ≤ A 1 S ∧ 99 * S ≤ S * S ∧ s.s.N * s.s.N ≤ S * S ∧ 99 ≤ S := by
    unfold w524132 at w069654
    exact ⟨le_trans (Nat.mul_le_mul_right _ (by nlinarith)) tb, Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul w211120 w211120, by omega⟩
  clear tb
  generalize A 1 S = T' at *
  have w864910 := w214441 1 T'
  have a0 : 0 < A 3 (A 1 T') := K.P.v224196 (w263559 (w263559 w067630 1) 3)
  have cd : Fintype.card ((Fin s.s.N × Fin s.s.N) ⊕ Fin c₀) ≤ T' := by simp; omega
  have hc := fun (w : List (Fin s.s.N × Fin c₀)) J (l : w.length ≤ c₀) => sl _ _ _ (w287700 s.H s.μ w J) (w263559 w067630 1) (by simp; omega) (by simp; omega) (by
    rintro _ ⟨i, j, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact w172116 (w250485 w067630 cd s.H w710186 Sum.inr w i j) (w325292 (by omega))
    · exact w172116 (w601015 w067630 cd (by simp; omega) (w250485 w067630 cd s.H w710186 Sum.inr w i) fun i => w913296 ((K.P.v224196 w067630).trans (w180749 _ _)) _) (w325292 (by omega)))
  obtain ⟨M, m1, w066881, w894543⟩ := w893379 sl (Fin 2) (Fin s.s.N) w067630 (by simp; omega) k X L hX hL g
  obtain ⟨u, u1, w780697, t, w991243, u4⟩ := w507647 ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [w581521.w476069.w880083, w581521.w476069.w880083, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) w991243
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (w780697 p k).1
  obtain ⟨w, z, rfl⟩ := v498322 u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have w579066 : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have w733344 : ∀ a, a ∈ w778375 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', w456038, w475049, w303567, w824431, w353047⟩ := hc w {i | s.H.wt i ∉ Λ} (v1.trans_le u1) (fun q => M q.1 q.2) k _ fd
    (hX.trans (le_self_pow₀ (by linarith) a0.ne')) (fun q => m1 _ _) ⟨z, (w938328 _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * v489123 s.H w z = q from u4.symm]
          exact (w733344 _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (w066881 l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [w938328] at w353047
  have w601501 : ∀ v, (∀ l, L l *ᵥ v = 0) → v489123 s.H w b *ᵥ v ∈ w778375 s Λ := fun v h => (w733344 _).2 fun i a => by
    rw [← w894543 v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (w353047.2 i a j) (v j))
  refine ⟨k', b, w456038, w475049, w303567.trans (Nat.mul_le_mul_right _ (Nat.le_mul_self _)),
    fun i => ⟨(w824431 i).1, w539048.mono (w824431 i).2 (Real.exp_le_exp.2 (by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _))⟩,
    _, w559528 _ w w579066 _ b fun i => Subring.subset_closure ⟨i, rfl⟩, w353047.1, fun v => ⟨fun h => (e v).1 ((w733344 _).2 (w661075 (R.1 q m).1.1
      (R.1 _ (w559528 _ w w579066 ⊤ b fun _ => trivial)).1.1 _ (fun v a => (w733344 _).1 (w601501 v ((e v).1 ((w733344 _).2 a)))) v ((w733344 _).1 h))), w601501 v⟩⟩
end w399838.w814828.w658096
