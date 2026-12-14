module

public import P.M78752

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι J : Type}

lemma w662754 (S : Finset J) : ∀ {ι : Type} {a b : (ι → F) → J → F} {o : (ι → F) → F}, (∀ j, w843220 (a · j)) →
    (∀ j, w843220 (b · j)) → w843220 o → w516496 (129 * #S + 1) fun x => v777704 (o x = ∑ j ∈ S, a x j * b x j) := by
  induction S using Finset.induction_on with
  | empty => exact fun _ _ h => w722664 h h h fun u _ _ => u = 0
  | insert j S k ih =>
    intro ι a b o ha hb ho
    refine w550935 (w243959 (w782360 (ih (fun j => (ha j).w876644 .inl) (fun j => (hb j).w876644 .inl) (.v910903 (.inr ())))
      (w638728 (g := fun x => ![o fun i => x (.inl i), a (fun i => x (.inl i)) j, b (fun i => x (.inl i)) j, x (.inr ())])
      (fun i => by fin_cases i; exacts [ho.w876644 _, (ha j).w876644 _, (hb j).w876644 _, .v910903 _]) fun v => v777704 (v 0 = v 1 * v 2 + v 3)))
      (fun x _ => ∑ j ∈ S, a x j * b x j) fun x u => ?_) (by simp [k]; omega)
    simp only [sum_insert k, funext_iff, Unique.forall_iff]
    exact and_congr_right fun h => by rw [← show u () = ∑ j ∈ S, a x j * b x j from h]; rfl
lemma w053546 (S : Finset J) : ∀ {ι : Type} {a : (ι → F) → J → F} {o o' : (ι → F) → F}, (∀ j, w843220 (a · j)) → w843220 o →
    w843220 o' → w516496 (258 * #S + 1) fun x => v777704 (o x = v777704 (1 ≤ #{j ∈ S | a x j = 1}) ∧ o' x = v777704 (2 ≤ #{j ∈ S | a x j = 1})) := by
  induction S using Finset.induction_on with
  | empty => exact fun _ h h' => w987486 (w722664 h h' h fun u v _ => u = 0 ∧ v = 0) fun x => by simp
  | insert j S k ih =>
    intro ι a o o' ha ho ho'
    refine w550935 (w243959 (w782360 (ih (fun j => (ha j).w876644 .inl) (.v910903 (.inr false)) (.v910903 (.inr true)))
      (w638728 (g := fun x => ![o fun i => x (.inl i), o' fun i => x (.inl i), a (fun i => x (.inl i)) j, x (.inr false),
      x (.inr true)]) (fun i => by fin_cases i; exacts [ho.w876644 _, ho'.w876644 _, (ha j).w876644 _, .v910903 _, .v910903 _]) fun v =>
      v777704 ((v 2 = 1 → v 0 = 1 ∧ v 1 = v 3) ∧ (v 2 ≠ 1 → v 0 = v 3 ∧ v 1 = v 4))))
      (fun x b => v777704 (cond b 2 1 ≤ #{j ∈ S | a x j = 1})) fun x u => ?_) (by simp [k]; omega)
    simp only [funext_iff, Bool.forall_bool, cond, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, filter_insert]
    refine and_congr_right fun h => ?_
    split_ifs with q
    · rw [card_insert_of_notMem (by simp [k]), h.1]; simp [q]; intro; congr!
    · rw [h.1, h.2]; simp [q]; congr!

variable [Fintype J] {P : Type} [Fintype P] [DecidableEq P]
def v345744 (g : J → P) (A : Finset J) : Finset J := {j ∈ A | 2 ≤ #{i ∈ A | g i = g j}}
lemma w766337 (g : J → P) {A B} (h : A ⊆ B) : v345744 g A ⊆ v345744 g B := fun j k => by
  simp only [v345744, mem_filter] at *; exact ⟨h k.1, k.2.trans (card_le_card (filter_subset_filter _ h))⟩
lemma w231324 (A : Finset J) (u : ℕ) :
    #{g : J → P | 2 * u ≤ #(v345744 g A) + 1} ≤ 2 ^ #A * (#A ^ u * card P ^ (card J - u)) := by
  refine (card_le_card (t := (A.powersetCard u).biUnion fun B => {g | ∀ b ∈ B, ∃ a ∈ A, a ∉ B ∧ g a = g b}) fun g h => ?_).trans
    ((card_biUnion_le_card_mul _ _ _ fun B h => ?_).trans (Nat.mul_le_mul_right _ (by simpa using Nat.choose_le_two_pow ..)))
  · obtain ⟨R, r1, r2, w080042⟩ := exists_subset_injOn_image_eq_of_surjOn (f := g) (v345744 g A) ((v345744 g A).image g) (by simp [Set.surjOn_image])
    have := mul_card_image_le_card (f := g) (v345744 g A) 2 fun p q => by
      obtain ⟨j, o, rfl⟩ := mem_image.1 q
      exact (mem_filter.1 o).2.trans (card_le_card fun i => by simp +contextual [v345744, (mem_filter.1 o).2])
    rw [← w080042, card_image_of_injOn r2] at this
    obtain ⟨B, w747348, w583709⟩ := exists_subset_card_eq (s := v345744 g A \ R) (n := u) (by
      have := (mem_filter.1 h).2; rw [card_sdiff_of_subset (coe_subset.1 r1)]; omega)
    refine mem_biUnion.2 ⟨B, mem_powersetCard.2 ⟨w747348.trans (sdiff_subset.trans (filter_subset ..)), w583709⟩,
      mem_filter.2 ⟨mem_univ _, fun b k => ?_⟩⟩
    obtain ⟨a, a1, a2⟩ := mem_image.1 (w080042 ▸ mem_image_of_mem g (sdiff_subset (w747348 k)))
    exact ⟨a, filter_subset _ _ (r1 a1), fun q => (mem_sdiff.1 (w747348 q)).2 a1, a2⟩
  · rw [← Fintype.card_coe]
    choose f f1 f2 w207706 using fun (g : ({g | ∀ b ∈ B, ∃ a ∈ A, a ∉ B ∧ g a = g b} : Finset (J → P))) (b : B) =>
      (mem_filter.1 g.2).2 b b.2
    refine (Fintype.card_le_of_injective (fun g => (fun b => (⟨f g b, f1 g b⟩ : A), fun j : {j // j ∉ B} => g.1 j))
      fun g g' e => Subtype.ext (funext fun j => ?_)).trans (by simp [(mem_powersetCard.1 h).2])
    have e2 := fun j k => congrFun (congrArg Prod.snd e) ⟨j, k⟩
    by_cases k : j ∈ B
    · exact (w207706 g ⟨j, k⟩).symm.trans ((e2 _ (f2 g _)).trans ((congrArg (fun a : A => g'.1 a)
        (congrFun (congrArg Prod.fst e) ⟨j, k⟩)).trans (w207706 ..)))
    · exact e2 j k

lemma w671091 {i a : ℕ} (a0 : 0 < a) (w513829 : card J ≤ 2 ^ i * a) : ∃ g : Fin (i + 4) → J → Fin (256 * a),
    ∀ A : Finset J, #A ≤ a → ∃ r, 2 * #(v345744 (g r) A) ≤ #A := by
  by_contra h
  push Not at h
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((256 * a) ^ card J) ^ (i + 4) := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ by positivity
  have := (card_le_card (s := univ) (t := (range a).biUnion fun s => (univ.powersetCard (s + 1)).biUnion fun A =>
    Fintype.piFinset fun _ => {g | 2 * (s / 4 + 1) ≤ #(v345744 g A) + 1}) fun g _ => by
      obtain ⟨A, h1, h2⟩ := h g
      have := (h2 0).trans_le (Nat.mul_le_mul_left _ (card_le_card (filter_subset ..)))
      simp only [mem_biUnion, mem_range, mem_powersetCard, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
      exact ⟨#A - 1, by omega, A, ⟨subset_univ _, by omega⟩, fun r => by have := h2 r; omega⟩).trans card_biUnion_le
  refine absurd ((Nat.cast_le (α := ℝ)).2 this) (not_le.2 ?_)
  rw [Nat.cast_sum]
  refine (sum_le_sum (g := fun s => (1 / 2) ^ s * (M / 4)) fun s k => ?_).trans_lt (by
    rw [← sum_mul]; simp only [card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast
    nlinarith [sum_geometric_two_le a])
  rcases lt_or_ge (card J) (s + 1) with q | q
  · rw [powersetCard_eq_empty.2 q]; simp; positivity
  refine (Nat.cast_le.2 (card_biUnion_le_card_mul _ _ ((2 ^ (s + 1) * ((s + 1) ^ (s / 4 + 1) * (256 * a) ^ (card J - (s / 4 + 1)))) ^
    (i + 4)) fun A k => ?_)).trans ?_
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← (mem_powersetCard.1 k).2]
    exact Nat.pow_le_pow_left (by simpa using w231324 (P := Fin (256 * a)) A _) _
  obtain ⟨ρ, w873201, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * a = s + 1 := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have w288486 : ρ ≤ 1 := le_of_mul_le_mul_right (by rw [hρ, one_mul]; exact_mod_cast mem_range.1 k) (Nat.cast_pos.2 a0)
  have c1 : ((card J).choose (s + 1) : ℝ) * ρ ^ (s + 1) ≤ (2 ^ i * 3) ^ (s + 1) := by
    refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div ..) (by positivity)).trans ?_
    have := (Real.pow_div_factorial_le_exp (s + 1 : ℕ) (by positivity) (s + 1)).trans (Real.exp_one_pow _).ge
    rw [div_mul_eq_mul_div, ← mul_pow, mul_pow (2 ^ i)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (this.trans (pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _))
      (by positivity))
    rw [mul_div_assoc', ← mul_pow]; gcongr ?_ ^ _ / _
    rify at w513829; push_cast; rw [← hρ]; nlinarith
  obtain ⟨u, hu⟩ : ∃ u, s / 4 + 1 = u := ⟨_, rfl⟩
  have c2 : (2:ℝ) ^ (s + 1) * ((s + 1) ^ u * (256 * a) ^ (card J - u)) ≤ (1 / 2) ^ (s + 1) * ρ ^ u * (256 * a) ^ card J := by
    have : (2:ℝ) ^ (s + 1) ≤ (1 / 2) ^ (s + 1) * 256 ^ u := by
      rw [one_div, inv_pow, le_inv_mul_iff₀ (by positivity), ← pow_add, show (256:ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by omega)
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    rw [← hρ, ← pow_sub_mul_pow _ (show u ≤ card J by omega)]; simp only [mul_pow]; ring
  rw [hu, card_powersetCard, card_univ]; push_cast
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c2 _) (by positivity)).trans ?_
  rw [mul_pow, mul_pow, ← hM, ← pow_mul ρ, pow_right_comm, ← mul_assoc, mul_left_comm, mul_div_assoc', mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one w873201.le w288486
    (show s + 1 ≤ u * (i + 4) by nlinarith [show s + 1 ≤ u * 4 by omega])) (by positivity)).trans c1) (by positivity)).trans ?_) M0.le
  rw [← mul_pow, show (1 / 2 : ℝ) ^ (i + 4) * (2 ^ i * 3) = 3 / 16 by rw [pow_add, one_div, inv_pow]; field_simp; norm_num,
    pow_succ, div_eq_mul_inv _ 4]
  refine (mul_le_mul (pow_le_pow_left₀ (b := 1 / 2) (by norm_num) (by norm_num) s) (show 3 / 16 ≤ (1 / 4 : ℝ) by norm_num)
    (by norm_num) (by positivity)).trans (by norm_num)

theorem v748064 : v542655 := by
  refine ⟨10 ^ 4, fun J Kv _ _ i a k w513829 ha => ?_⟩
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨Empty, inferInstance, fun _ => isEmptyElim, by simp, fun _ _ j => isEmptyElim j,
      w987486 w051011 fun x => by simp [wt]⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le w513829)
  obtain ⟨g, hg⟩ := w671091 a0 w513829
  obtain ⟨D, hD⟩ : ∃ D, i + 4 = D + 1 := ⟨i + 3, rfl⟩
  revert g; rw [hD]; intro g hg
  let G := fun t => g (Fin.ofNat _ t)
  obtain ⟨A, w160042, As⟩ : ∃ A : (J → F) → ℕ → Finset J, (∀ S, A S 0 = univ.filter (S · = 1)) ∧
    ∀ S t, A S (t + 1) = v345744 (G t) (A S t) := ⟨fun S t => t.rec {j | S j = 1} fun t B => v345744 (G t) B, fun _ => rfl, fun _ _ => rfl⟩
  have w464246 : ∀ S, Antitone (A S) := fun S => antitone_nat_of_succ_le fun t => As S t ▸ filter_subset ..
  have w457948 : ∀ q (r : Fin (D + 1)), Fin.ofNat (D + 1) ((D + 1) * q + r) = r := fun q r => Fin.ext (by
    simp [Nat.mod_eq_of_lt r.2])
  have fin : ∀ S j, ∃ t, wt S ≤ a → S j = 1 → t < (D + 1) * (k + 1) ∧ ∀ s, j ∈ A S s ↔ s ≤ t := fun S j => by
    by_cases h : wt S ≤ a ∧ S j = 1
    swap; · exact ⟨0, fun p q => absurd ⟨p, q⟩ h⟩
    have : ∀ q, 2 ^ q * #(A S ((D + 1) * q)) ≤ a := fun q => by
      induction q with
      | zero => simpa [w160042, wt] using h.1
      | succ q ih =>
        obtain ⟨r, e⟩ := hg _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans ih)
        have := card_le_card ((w464246 S (show (D + 1) * q + r + 1 ≤ (D + 1) * (q + 1) by have := r.2; linarith)).trans
          ((As ..).le.trans (w766337 _ (w464246 S (Nat.le_add_right ..)))))
        simp only [G, w457948] at this
        exact le_trans (by rw [pow_succ, mul_assoc]; gcongr; omega) ih
    have e : j ∉ A S ((D + 1) * (k + 1)) := fun q => by
      have := (Nat.le_mul_of_pos_right _ (card_pos.2 ⟨j, q⟩)).trans (this _); omega
    have ex : ∃ t, j ∉ A S t := ⟨_, e⟩
    have l := Nat.find_min' ex e
    have z : Nat.find ex ≠ 0 := by simp [w160042, h.2]
    exact ⟨Nat.find ex - 1, fun _ _ => ⟨by omega, fun s => ⟨fun q => by_contra fun r => Nat.find_spec ex (w464246 S (by omega) q),
      fun q => not_not.1 (Nat.find_min ex (by omega))⟩⟩⟩
  choose τ hτ using fin
  refine ⟨Fin (D + 1) × Fin (256 * a), inferInstance, fun S j => (Fin.ofNat _ (τ S j), G (τ S j) j), by simp [← hD]; nlinarith,
    fun S h j hj j' hj' e => ?_, ?_⟩
  · wlog l : τ S j ≤ τ S j' generalizing j j'
    · exact (this _ hj' _ hj e.symm (le_of_not_ge l)).symm
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have m := ((hτ S j h hj).2 _).2 le_rfl
    refine by_contra fun n => absurd (((hτ S j h hj).2 (τ S j + 1)).1 ?_) (by omega)
    exact As .. ▸ mem_filter.2 ⟨m, one_lt_card.2 ⟨j, by simp [m], j', mem_filter.2 ⟨((hτ S j' h hj').2 _).2 l,
      (congrArg (g · j') e1).trans e2.symm⟩, n⟩⟩
  obtain ⟨T, hT⟩ : ∃ T, (D + 1) * (k + 1) = T := ⟨_, rfl⟩
  let B := (Fin T × J ⊕ Fin T × Fin (256 * a) × Bool) ⊕ J × Fin (D + 1)
  let al := fun (x : (J ⊕ (J ⊕ Fin (D + 1) × Fin (256 * a)) × Kv) ⊕ B → F) (t : Fin (T + 1)) j =>
    x (Fin.cases (.inl (.inl j)) (fun t => .inr (.inl (.inl (t, j)))) t)
  have fib : ∀ (c : ℕ) (f : J → Fin (256 * a)), ∑ p, (c * #{j | f j = p} + 1) = c * card J + 256 * a := fun c f => by
    rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_card_fiberwise (by simp)]; simp
  have all : ∀ {ι J : Type} [Fintype J] {s : J → ℕ} {p : J → (ι → F) → Prop}, (∀ j, w516496 (s j) fun x => v777704 (p j x)) →
      w516496 (∑ j, s j) fun x => v777704 (∀ j, p j x) := fun h => w987486 (w516496.w453232 h) fun x => (w781523 _).symm
  refine w550935 (w243959 (B := B) (w782360 (w782360 (w915655 (w := k + i) (n := a) (fun j => w843220.v910903 (.inl (.inl j)))
    (w513829.trans_lt (by rw [pow_succ, pow_add]; nlinarith [Nat.two_pow_pos i, Nat.two_pow_pos k]))
    (ha.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))) (w624417 fun t : Fin T => w782360 (w550935 (all fun p =>
      w053546 {j | G t j = p} (a := fun x => al x t.castSucc) (fun _ => .v910903 _) (.v910903 (.inr (.inl (.inr (t, p, false)))))
      (.v910903 (.inr (.inl (.inr (t, p, true)))))) (fib ..).le) (w624417 fun j => w722664 (f := (al · t.succ j))
      (g := (al · t.castSucc j)) (.v910903 _) (.v910903 _) (.v910903 (.inr (.inl (.inr (t, G t j, true))))) fun u v w => u = v * w)))
    (w782360 (w624417 fun j => all fun r => w662754 {t : Fin T | Fin.ofNat (D + 1) t = r} (a := fun x t => al x t.castSucc j)
      (b := fun x t => 1 + al x t.succ j) (fun _ => .v910903 _) (fun _ => (w843220.v910903 _).map (1 + ·)) (.v910903 (.inr (.inr (j, r)))))
    (w624417 fun r => w624417 fun c : Kv => w550935 (all fun p => w662754 {j | g r j = p} (fun j => .v910903 (.inr (.inr (j, r))))
      (fun j => .v910903 (.inl (.inr (.inl j, c)))) (.v910903 (.inl (.inr (.inr (r, p), c))))) (fib ..).le)))
    (fun x => Sum.elim (Sum.elim (fun y => v777704 (y.2 ∈ A (fun j => x (.inl j)) (y.1 + 1))) fun y =>
      v777704 (cond y.2.2 2 1 ≤ #{j ∈ A (fun j => x (.inl j)) y.1 | G y.1 j = y.2.1})) fun y =>
      v777704 (x (.inl y.1) = 1 ∧ Fin.ofNat _ (τ (fun j => x (.inl j)) y.1) = y.2)) fun x u => ?_) ?_
  swap
  · rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_card_fiberwise (by simp)]
    have := Nat.le_mul_of_pos_left a (Nat.two_pow_pos i)
    simp only [B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_univ, sum_const, smul_eq_mul, ← hT]
    generalize 2 ^ i * a = n at *
    refine le_trans (b := (D + 1) * (2000 * n * (card Kv + k + i + 1))) ?_ (by rw [← hD]; nlinarith [(n * (card Kv + k + i + 1)).zero_le])
    have h1 := Nat.mul_le_mul_left ((D + 1) * (k + 1)) w513829; have h2 := Nat.mul_le_mul_left ((D + 1) * (k + 1)) this
    have h3 := Nat.mul_le_mul_left ((D + 1) * card Kv) w513829; have h4 := Nat.mul_le_mul_left ((D + 1) * card Kv) this
    have h5 := Nat.mul_le_mul_left (D + 1) w513829
    have w911673 := Nat.mul_le_mul (show card J + 1 ≤ 2 * n by omega) (Nat.le_mul_of_pos_left (k + i + 1) D.succ_pos)
    linarith [((D + 1) * n * k).zero_le, ((D + 1) * n * i).zero_le, ((D + 1) * n * card Kv).zero_le, ((D + 1) * n).zero_le]
  simp only [w419078, Sum.elim_inl, Sum.elim_inr]
  generalize hS : (fun j => x (.inl j)) = S
  have hS' := congrFun hS
  by_cases w : wt S ≤ a
  swap; · exact iff_of_false (fun h => w (by simp only [hS'] at h; unfold wt; convert h.1.1)) fun h => w h.2.1
  have e1 : ∀ p : Prop, (v777704 p : F) = 1 ↔ p := fun p => by by_cases p <;> simp [*]
  have z : ∀ j, al (Sum.elim x u) 0 j = v777704 (j ∈ A S 0) := fun j => by simp [al, w160042, w200800, hS']
  have w456038 : ∀ (t : ℕ) p, ({j ∈ ({j | G t j = p} : Finset J) | j ∈ A S t} : Finset J) = {j ∈ A S t | G t j = p} :=
    fun t p => by ext; simp [and_comm]
  have w475049 : ∀ t j, (v777704 (j ∈ A S (t + 1)) : F) = v777704 (j ∈ A S t) * v777704 (2 ≤ #{i ∈ A S t | G t i = G t j}) := fun t j => by
    simp only [w123454, As, v345744, mem_filter]
  have w303567 : ∀ j r, ∑ t : Fin T with Fin.ofNat (D + 1) t.1 = r, (v777704 (j ∈ A S t.1) * (1 + v777704 (j ∈ A S (t.1 + 1))) : F) =
      v777704 (S j = 1 ∧ Fin.ofNat _ (τ S j) = r) := fun j r => by
    by_cases q : S j = 1
    · obtain ⟨l, m⟩ := hτ S j w q
      rw [sum_filter, Fintype.sum_eq_single ⟨_, hT ▸ l⟩ fun t n => by
        rcases (Fin.val_ne_iff.2 n).lt_or_gt with o | o <;> simp [m, o.le, o, o.not_ge, Nat.succ_le_iff]; exact fun _ => rfl]
      simp [m, q, w077934]
    · rw [w689352 fun o => q o.1]
      exact sum_eq_zero fun t _ => mul_eq_zero_of_left (w689352 fun o => q (by simpa [w160042] using w464246 S t.1.zero_le o)) _
  have w824431 : ∀ r p c, ∑ j with g r j = p, v777704 (S j = 1 ∧ Fin.ofNat _ (τ S j) = r) * x (.inr (.inl j, c)) =
      ∑ j, v777704 (S j = 1 ∧ (Fin.ofNat _ (τ S j), G (τ S j) j) = (r, p)) * x (.inr (.inl j, c)) := fun r p c => by
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [← boole_mul, ← w077934, ← mul_assoc, w123454]; congr 2; simp only [G, Prod.mk.injEq]; grind
  simp only [hS']
  refine ⟨fun ⟨⟨_, h1⟩, h2, h3⟩ => ?_, fun ⟨h1, _, h3⟩ => ?_⟩
  · have b : ∀ t : Fin (T + 1), ∀ j, al (Sum.elim x u) t j = v777704 (j ∈ A S t) := fun t => by
      induction t using Fin.induction with
      | zero => exact z
      | succ t ih => intro j; rw [(h1 t).2, ((h1 t).1 _).2]; simp only [ih, e1, Fin.val_castSucc, w456038, Fin.val_succ, w475049]
    simp only [b, e1, Fin.val_castSucc, Fin.val_succ, w456038, w303567] at h1 h2
    simp only [h2, w824431] at h3
    refine ⟨funext ?_, w, fun p c => h3 _ _ _⟩
    rintro ((⟨t, j⟩ | ⟨t, p, _ | _⟩) | y)
    exacts [b t.succ j, ((h1 t).1 p).1, ((h1 t).1 p).2, h2 _ _]
  · have b : ∀ t : Fin (T + 1), ∀ j, al (Sum.elim x u) t j = v777704 (j ∈ A S t) := fun t j => by
      cases t using Fin.cases; exacts [z j, congrFun h1 _]
    simp only [b, e1, Fin.val_castSucc, Fin.val_succ, w456038, w303567]
    simp only [h1, Sum.elim_inl, Sum.elim_inr, w824431, w475049, h3, cond, implies_true, and_true]
    unfold wt at w; convert w

end
end w357961.v810778
