module

public import P.M00675
import P.M08141

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix

variable {A : v746865} (d : v622112 A) {κ : Type} [Fintype κ] [DecidableEq κ]

namespace w844254

def w738933 (κ : Type) (a b : ℕ) : Matrix (Fin a × κ) (Fin (a + b) × κ) ℚ :=
  w357961.w996693 ℚ fun p : Fin a × κ => (Fin.castAdd b p.1, p.2)

def w310204 (κ : Type) (a b : ℕ) : Matrix (Fin b × κ) (Fin (a + b) × κ) ℚ :=
  w357961.w996693 ℚ fun p : Fin b × κ => (Fin.natAdd a p.1, p.2)

omit [Fintype κ] in
theorem w069513 {m : ℕ} (j : Fin m) : w715969 (κ := κ) j = w357961.w996693 ℚ fun k : κ => (j, k) := by
  ext k q
  simp only [w715969, w357961.w996693, Matrix.of_apply]
  by_cases h : q = (j, k) <;> simp [h]

theorem w596197 {m : ℕ} {G : A.M.Sub (Fin m × κ)} {j : ℕ} {x : Fin m × κ → A.M.W} :
    x ∈ (w207480 G j).1 ↔ x ∈ G.1 ∧ ∀ p : Fin m × κ, (p.1 : ℕ) < j → x p = 0 := by
  have key : ∀ p : Fin m × κ, w357961.v089970 A.M.W (Matrix.of fun p q : Fin m × κ =>
      if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) x p = if (p.1 : ℕ) < j then x p else 0 := by
    intro p
    rw [w357961.w830422, Finset.sum_eq_single p]
    · by_cases hp : (p.1 : ℕ) < j <;> simp [hp]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  unfold w207480
  rw [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot, funext_iff]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [key, Pi.zero_apply]
  by_cases hp : (p.1 : ℕ) < j <;> simp [hp]

theorem w798600 {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.v968609 G) (j : ℕ) : A.v968609 (w207480 G j) :=
  v746865.w067405 hG (v746865.w258868 _ v746865.w870049)

theorem w769877 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : w207480 G 0 = G := by
  refine v747052.Sub.ext fun x => ?_
  rw [w596197]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩⟩

theorem w432522 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : w207480 G m = ⊥ := by
  refine v747052.Sub.ext fun x => ?_
  rw [w596197, v747052.Sub.v254729, Submodule.mem_bot]
  constructor
  · rintro ⟨-, h⟩
    funext p
    exact h p p.1.isLt
  · rintro rfl
    exact ⟨zero_mem _, fun _ _ => rfl⟩

theorem w473568 {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : Fin m) :
    w207480 G j ⊓ v747052.Sub.v663963 (w715969 (κ := κ) j) ⊥ = w207480 G ((j : ℕ) + 1) := by
  refine v747052.Sub.ext fun x => ?_
  rw [v747052.Sub.v105341, Submodule.mem_inf, w596197, w596197, w069513,
    v747052.Sub.w336600, v747052.Sub.v254729, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨hx, h0⟩, h1⟩
    refine ⟨hx, fun p hp => ?_⟩
    rcases Nat.lt_or_ge (p.1 : ℕ) j with h | h
    · exact h0 p h
    · have e : p = (j, p.2) := Prod.ext (Fin.ext (show (p.1 : ℕ) = j by omega)) rfl
      rw [e]
      exact congrFun h1 p.2
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, fun p hp => h0 p (by omega)⟩,
      funext fun k => h0 (j, k) (show (j : ℕ) < j + 1 by omega)⟩

theorem w519597 {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) {j : ℕ} (hj : j ≤ a) :
    (w207480 G j).map (w738933 κ a b) = w207480 (G.map (w738933 κ a b)) j := by
  refine v747052.Sub.ext fun y => ?_
  rw [w738933, v747052.Sub.w708436, w596197, v747052.Sub.w708436]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [w596197] at hx
    exact ⟨⟨x, hx.1, rfl⟩, fun p hp => hx.2 (Fin.castAdd b p.1, p.2) hp⟩
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    refine ⟨x, w596197.2 ⟨hx, fun p hp => ?_⟩, rfl⟩
    have hpa : (p.1 : ℕ) < a := lt_of_lt_of_le hp hj
    have e : (Fin.castAdd b (⟨p.1, hpa⟩ : Fin a), p.2) = p := Prod.ext (Fin.ext rfl) rfl
    rw [← e]
    exact h0 (⟨p.1, hpa⟩, p.2) hp

theorem w788748 {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) (i : ℕ) :
    (w207480 G (a + i)).map (w310204 κ a b) = w207480 ((w207480 G a).map (w310204 κ a b)) i := by
  refine v747052.Sub.ext fun y => ?_
  rw [w310204, v747052.Sub.w708436, w596197, v747052.Sub.w708436]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [w596197] at hx
    refine ⟨⟨x, w596197.2 ⟨hx.1, fun p hp => hx.2 p (by omega)⟩, rfl⟩, fun p hp => ?_⟩
    exact hx.2 (Fin.natAdd a p.1, p.2) (show a + (p.1 : ℕ) < a + i by omega)
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    rw [w596197] at hx
    refine ⟨x, w596197.2 ⟨hx.1, fun p hp => ?_⟩, rfl⟩
    by_cases ha : (p.1 : ℕ) < a
    · exact hx.2 p ha
    · have hlt := p.1.isLt
      have hpb : (p.1 : ℕ) - a < b := by omega
      have e : (Fin.natAdd a (⟨(p.1 : ℕ) - a, hpb⟩ : Fin b), p.2) = p :=
        Prod.ext (Fin.ext (show a + ((p.1 : ℕ) - a) = p.1 by omega)) rfl
      rw [← e]
      exact h0 (⟨(p.1 : ℕ) - a, hpb⟩, p.2) (show (p.1 : ℕ) - a < i by omega)

theorem w954166 {ι κ' : Type} [Fintype ι] [Fintype κ'] {S : A.M.Sub ι} (hS : A.v968609 S)
    {f : κ' → ι} (hf : Function.Injective f) : d.w921249 S (w357961.w996693 ℚ f) ≤ Fintype.card ι * Real.log 2 := by
  classical
  let e : κ' ⊕ {i // i ∉ Set.range f} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have he : ∀ s k, e s = f k ↔ s = Sum.inl k := by
    intro s k
    rcases s with k' | ⟨c, hc⟩
    · have h : e (Sum.inl k') = f k' := rfl
      rw [h, hf.eq_iff]
      constructor
      · rintro rfl
        rfl
      · intro h'
        exact Sum.inl_injective h'
    · have h : e (Sum.inr ⟨c, hc⟩) = c := rfl
      rw [h]
      exact ⟨fun h' => (hc ⟨k, h'.symm⟩).elim, fun h' => nomatch h'⟩
  have w841431 : (w357961.w996693 ℚ f).submatrix (Equiv.refl κ').symm e.symm.symm =
      w837720 ℚ (w179921 κ' {i // i ∉ Set.range f}) := by
    ext k s
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, w357961.w996693,
      w837720, Matrix.map_apply, w179921]
    by_cases h : s = Sum.inl k
    · have h' : e s = f k := (he s k).2 h
      subst h
      simp [h']
    · have h' : ¬ e s = f k := fun h' => h ((he s k).1 h')
      simp [h, h']
  have h1 := d.w135930 e.symm (Equiv.refl κ') hS (w357961.w996693 ℚ f)
  rw [w841431, d.w830389 (v746865.w807091 (w223589 ℚ e.symm) hS)] at h1
  rw [← h1]
  have h2 := w748890.w959115 d (v746865.w807091 (w223589 ℚ e.symm) hS)
  rwa [Fintype.card_congr e] at h2

theorem w986387 {a b : ℕ} {G : A.M.Sub (Fin (a + b) × κ)} (hG : A.v968609 G) :
    w569136 d G = d.w921249 G (w738933 κ a b) + w569136 d (G.map (w738933 κ a b)) +
      d.w921249 (w207480 G a) (w310204 κ a b) + w569136 d ((w207480 G a).map (w310204 κ a b)) := by
  have hw := w798600 hG
  have h1 : ∀ j : Fin a, d.w921249 (w207480 G (Fin.castAdd b j : ℕ)) (w715969 (κ := κ) (Fin.castAdd b j)) =
      d.w921249 (w207480 G j) (w738933 κ a b) - d.w921249 (w207480 G ((j : ℕ) + 1)) (w738933 κ a b) +
        d.w921249 (w207480 (G.map (w738933 κ a b)) j) (w715969 (κ := κ) j) := by
    intro j
    have hm : w715969 (κ := κ) (Fin.castAdd b j) = w715969 (κ := κ) j * w738933 κ a b := by
      rw [w069513, w069513, w738933, w357961.w970506]
      rfl
    have hk := w473568 G (Fin.castAdd b j)
    simp only [Fin.val_castAdd] at hk ⊢
    have := d.w912273 (hw j) (w715969 (κ := κ) j) (w738933 κ a b)
    rw [← hm, hk, w519597 G j.isLt.le] at this
    linarith
  have h2 : ∀ i : Fin b, d.w921249 (w207480 G (Fin.natAdd a i : ℕ)) (w715969 (κ := κ) (Fin.natAdd a i)) =
      d.w921249 (w207480 G (a + i)) (w310204 κ a b) - d.w921249 (w207480 G (a + i + 1)) (w310204 κ a b) +
        d.w921249 (w207480 ((w207480 G a).map (w310204 κ a b)) i) (w715969 (κ := κ) i) := by
    intro i
    have hm : w715969 (κ := κ) (Fin.natAdd a i) = w715969 (κ := κ) i * w310204 κ a b := by
      rw [w069513, w069513, w310204, w357961.w970506]
      rfl
    have hk := w473568 G (Fin.natAdd a i)
    simp only [Fin.val_natAdd] at hk ⊢
    have := d.w912273 (hw (a + i)) (w715969 (κ := κ) i) (w310204 κ a b)
    rw [← hm, hk, w788748 G (i : ℕ)] at this
    linarith
  have t1 : ∑ j : Fin a, (d.w921249 (w207480 G j) (w738933 κ a b) -
      d.w921249 (w207480 G ((j : ℕ) + 1)) (w738933 κ a b)) = d.w921249 G (w738933 κ a b) := by
    have hu : ∑ j : Fin a, (d.w921249 (w207480 G j) (w738933 κ a b) -
        d.w921249 (w207480 G ((j : ℕ) + 1)) (w738933 κ a b)) = ∑ j ∈ Finset.range a,
          (d.w921249 (w207480 G j) (w738933 κ a b) - d.w921249 (w207480 G (j + 1)) (w738933 κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun j => d.w921249 (w207480 G j) (w738933 κ a b) -
        d.w921249 (w207480 G (j + 1)) (w738933 κ a b)) a
    have h0 : d.w921249 (w207480 G a) (w738933 κ a b) = 0 :=
      d.w384732 (hw a) (by rw [w519597 G le_rfl, w432522])
    rw [hu, Finset.sum_range_sub', w769877, h0, sub_zero]
  have t2 : ∑ i : Fin b, (d.w921249 (w207480 G (a + i)) (w310204 κ a b) -
      d.w921249 (w207480 G (a + i + 1)) (w310204 κ a b)) = d.w921249 (w207480 G a) (w310204 κ a b) := by
    have hu : ∑ i : Fin b, (d.w921249 (w207480 G (a + i)) (w310204 κ a b) -
        d.w921249 (w207480 G (a + i + 1)) (w310204 κ a b)) = ∑ i ∈ Finset.range b,
          (d.w921249 (w207480 G (a + i)) (w310204 κ a b) - d.w921249 (w207480 G (a + i + 1)) (w310204 κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun i => d.w921249 (w207480 G (a + i)) (w310204 κ a b) -
        d.w921249 (w207480 G (a + i + 1)) (w310204 κ a b)) b
    have hs : ∑ i ∈ Finset.range b, (d.w921249 (w207480 G (a + i)) (w310204 κ a b) -
        d.w921249 (w207480 G (a + i + 1)) (w310204 κ a b)) =
          d.w921249 (w207480 G a) (w310204 κ a b) - d.w921249 (w207480 G (a + b)) (w310204 κ a b) :=
      Finset.sum_range_sub' (fun i => d.w921249 (w207480 G (a + i)) (w310204 κ a b)) b
    have h0 : d.w921249 (w207480 G (a + b)) (w310204 κ a b) = 0 := by
      rw [w432522]
      exact d.w384732 v746865.w870049 (v747052.Sub.v985778 _)
    rw [hu, hs, h0, sub_zero]
  unfold w569136
  rw [Fin.sum_univ_add]
  simp only [h1, h2, Finset.sum_add_distrib]
  linarith

theorem w710239 : ∀ (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.v968609 G →
    w569136 d G ≤ 2 * Real.log 2 * m * Fintype.card κ * (Nat.clog 2 m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G hG
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [w569136]
    · have h := w954166 d (w798600          hG ((0 : Fin 1) : ℕ)) (f := fun k : κ => ((0 : Fin 1), k))
        (fun k k' h => (Prod.ext_iff.1 h).2)
      have hc : (Fintype.card (Fin 1 × κ) : ℝ) = Fintype.card κ := by simp
      rw [hc, ← w069513] at h
      simp only [w569136, Fin.sum_univ_one, Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, zero_add,
        mul_one]
      nlinarith
  · obtain ⟨a, b, rfl, hba, ha, hb, w005232⟩ : ∃ a b, m = a + b ∧ b ≤ a ∧ a < m ∧ b < m ∧
        Nat.clog 2 m = Nat.clog 2 a + 1 :=
      ⟨(m + 1) / 2, m - (m + 1) / 2, by omega, by omega, by omega, by omega,
        by rw [Nat.clog_of_one_lt (by norm_num) (by omega)]; congr 2⟩
    have w982931 : ∀ n : ℕ, (Fintype.card (Fin n × κ) : ℝ) = n * Fintype.card κ := fun n => by
      simp [Fintype.card_prod]
    have hP : d.w921249 G (w738933 κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := w954166 d hG (f := fun p : Fin a × κ => (Fin.castAdd b p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [w982931] at this
    have hQ : d.w921249 (w207480 G a) (w310204 κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := w954166 d (w798600 hG a) (f := fun p : Fin b × κ => (Fin.natAdd a p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [w982931] at this
    have h1 := ih a ha (G.map (w738933 κ a b)) (v746865.w807091 _ hG)
    have h2 := ih b hb ((w207480 G a).map (w310204 κ a b)) (v746865.w807091 _ (w798600 hG a))
    have w438901 : (Nat.clog 2 b : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast Nat.clog_mono_right _ hba
    have hmono : 2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 b : ℝ) + 1) ≤
        2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 a : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) (Nat.cast_nonneg _)) hK)
    rw [w986387 d hG, w005232]
    push_cast at hP hQ ⊢
    linarith

end w844254

theorem w221512 {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.v968609 G) :
    w569136 d G = d.deg G - ∑ j : Fin m, d.deg ((w207480 G j).map (w715969 (κ := κ) j) : A.M.Sub κ) +
      ∑ j : Fin m, tor d (w207480 G j) (w715969 (κ := κ) j) := by
  have hk : ∀ j : Fin m, tor d (w207480 G j) (w715969 (κ := κ) j) =
      d.w921249 (w207480 G j) (w715969 (κ := κ) j) - d.deg (w207480 G j) +
        d.deg (w207480 G ((j : ℕ) + 1)) + d.deg ((w207480 G j).map (w715969 (κ := κ) j) : A.M.Sub κ) := by
    intro j
    unfold tor
    rw [w844254.w473568]
  have w033192 : ∑ j : Fin m, (d.deg (w207480 G j) - d.deg (w207480 G ((j : ℕ) + 1))) = d.deg G := by
    have hu : ∑ j : Fin m, (d.deg (w207480 G j) - d.deg (w207480 G ((j : ℕ) + 1))) =
        ∑ j ∈ Finset.range m, (d.deg (w207480 G j) - d.deg (w207480 G (j + 1))) :=
      Fin.sum_univ_eq_sum_range (fun j => d.deg (w207480 G j) - d.deg (w207480 G (j + 1))) m
    rw [hu, Finset.sum_range_sub', w844254.w769877, w844254.w432522, d.w978364, sub_zero]
  simp only [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib] at w033192 ⊢
  unfold w569136
  linarith

theorem w662346 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (κ : Type) [Fintype κ] [DecidableEq κ]
    (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.v968609 G →
      w569136 d G ≤ C * m * Fintype.card κ * (Nat.clog 2 m + 1) :=
  ⟨2 * Real.log 2, fun _ d _ _ _ m G hG => w844254.w710239 d m G hG⟩

end w920300.w403676
