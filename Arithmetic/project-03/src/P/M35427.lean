module
public import P.M48432

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial MeasureTheory

private def w962797 (n : ℕ) (k : Fin (2 * n - 1)) : ℕ := if (k : ℕ) < n then k else k - n + 1

private theorem w018489 (n : ℕ) (k : Fin (2 * n - 1)) : w962797 n k < n := by
  have := k.2
  unfold w962797
  split_ifs <;> omega

private def w583020 (n : ℕ) (hn : 1 ≤ n) : Option (Fin (2 * n - 1)) ≃ v973332 (w635352 n) where
  toFun
    | none => ⟨(1, 0), by simp only [w635352]; omega⟩
    | some k => ⟨(if (k : ℕ) < n then 0 else 1, w962797 n k), w018489 n k⟩
  invFun v :=
    if v.1.1 = 0 then some ⟨v.1.2, by have := v.2; simp only [w635352] at this; omega⟩
    else if v.1.2 = 0 then none
    else some ⟨v.1.2 + n - 1, by have := v.2; simp only [w635352] at this; omega⟩
  left_inv o := by
    rcases o with _ | k
    · simp
    · have := k.2
      by_cases h : (k : ℕ) < n
      · simp [h, w962797]
      · have h2 : ¬ (k : ℕ) - n + 1 = 0 := by omega
        simp only [h, ite_false, w962797, one_ne_zero, h2]
        congr 1
        ext
        simp only
        omega
  right_inv v := by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    simp only [w635352] at hj
    fin_cases l
    · simp [w962797, hj]
      rfl
    · rcases j with _ | j
      · simp
        rfl
      · simp only [Fin.mk_one, one_ne_zero, ite_false, Nat.add_one_ne_zero]
        have h1 : ¬ j + 1 + n - 1 < n := by omega
        simp only [h1, ite_false, w962797]
        congr 2
        omega

private theorem w908070 (n : ℕ) (hn : 1 ≤ n) (f : v973332 (w635352 n) → ℝ) :
    ∑ v, f v = f (w583020 n hn none) + ∑ k, f (w583020 n hn (some k)) := by
  rw [← (w583020 n hn).sum_comp, Fintype.sum_option]

private theorem w975539 (p n : ℕ) (ω : Fin 2 → ℝ) (a : v174850 (w635352 n)) :
    v957260 p ω a = ∑ v, ω v.1.1 * w269440 p v * a v := by
  rw [v957260, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul, mul_comm]

private def w964796 (n : ℕ) : Finset (Fin (2 * n - 1)) := {k | (k : ℕ) < n}

private theorem w248715 (n : ℕ) (hn : 1 ≤ n) : (w964796 n).card = n := by
  rw [w964796, Fin.card_filter_val_lt]
  omega

private theorem w908953 (p n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n - 1)) :
    w269440 p (w583020 n hn (some k)) = (p : ℝ) ^ w962797 n k * w269440 p (w583020 n hn none) := by
  simp only [w269440, w583020, Equiv.coe_fn_mk, w635352]
  ring

private theorem w414884 (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p) :
    w269440 p (w583020 n hn none) * (p : ℝ) ^ (n - 1) = 1 := by
  have h : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [w269440, w583020, Equiv.coe_fn_mk, w635352, zero_add, pow_one, h]
  field_simp

private theorem w701497 (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p)
    (k : Fin (2 * n - 1)) :
    w269440 p (w583020 n hn (some k)) = (p : ℝ)⁻¹ ^ (n - 1 - w962797 n k) := by
  have hl := w018489 n k
  have h : (p : ℝ) ^ n = p ^ (w962797 n k + 1) * p ^ (n - 1 - w962797 n k) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [w269440, w583020, Equiv.coe_fn_mk, w635352]
  rw [h, inv_pow]
  field_simp

private theorem w846341 (p n : ℕ) (hn : 1 ≤ n) (a : v174850 (w635352 n)) :
    v957260 p 1 a = w269440 p (w583020 n hn none) * a (w583020 n hn none) +
      ∑ k, w269440 p (w583020 n hn (some k)) * a (w583020 n hn (some k)) := by
  rw [w975539, w908070 n hn]
  simp

private theorem w637503 (p n : ℕ) (hn : 1 ≤ n) (a : v174850 (w635352 n)) :
    v957260 p w330731 a = ∑ k ∈ w964796 n,
      w269440 p (w583020 n hn (some k)) * a (w583020 n hn (some k)) := by
  rw [w975539, w908070 n hn, w964796, Finset.sum_filter]
  simp [w330731, w583020]

private theorem w669673 (p : ℝ) (hp : 2 ≤ p) (T : Finset ℕ) : ∑ i ∈ T, p⁻¹ ^ i ≤ 2 := by
  have hq : p⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos hp
  calc ∑ i ∈ T, p⁻¹ ^ i ≤ ∑ i ∈ T, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) hq i
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
          (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le _

private theorem w376559 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ w964796 n, w269440 p (w583020 n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => w701497 p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - w962797 n k)]
  · exact w669673 _ hp _
  · intro k hk k' hk' h
    simp only [w964796, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hk hk'
    simp only [w962797, hk, hk', ite_true] at h
    ext
    omega

private theorem w675069 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ (w964796 n)ᶜ, w269440 p (w583020 n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => w701497 p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - w962797 n k)]
  · exact w669673 _ hp _
  · intro k hk k' hk' h
    simp only [w964796, Finset.coe_compl, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hk hk'
    have := k.2
    have := k'.2
    simp only [w962797, hk, hk', ite_false] at h
    ext
    omega

private theorem w409730 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k, w269440 p (w583020 n hn (some k)) ≤ 4 := by
  rw [← Finset.sum_add_sum_compl (w964796 n)]
  linarith [w376559 p n hn hp, w675069 p n hn hp]

private def w255329 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    v174850 (w635352 n) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    ((w583020 n hn).symm v).elim (e * p ^ (n - 1) - ∑ k, p ^ w962797 n k * m k) m

private theorem w422002 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ)
    (k : Fin (2 * n - 1)) : w255329 p n hn e m (w583020 n hn (some k)) = m k := by
  simp [w255329]

private theorem w797264 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    w255329 p n hn e m (w583020 n hn none) =
      e * p ^ (n - 1) - ∑ k, p ^ w962797 n k * m k := by
  simp [w255329]

private theorem w855763 (p n : ℕ) (hn : 1 ≤ n) (m : Fin (2 * n - 1) → ℕ) :
    ∑ k, w269440 p (w583020 n hn (some k)) * (m k : ℝ) =
      w269440 p (w583020 n hn none) * ((∑ k, p ^ w962797 n k * m k : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w908953]
  ring

private theorem w725184 (p : ℕ) [Fact p.Prime] (n e ν : ℕ) (hn : 1 ≤ n)
    (hfin : {m : Fin (2 * n - 1) → ℕ |
      ∑ j, w269440 p (w583020 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.Finite) :
    {m : Fin (2 * n - 1) → ℕ |
        ∑ j, w269440 p (w583020 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard ≤
      (w855480 p n e).ncard ∧
    (w727083 p n e ν).ncard ≤ {m : Fin (2 * n - 1) → ℕ |
        ∑ j, w269440 p (w583020 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
        ∑ j ∈ w964796 n, w269440 p (w583020 n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw0 : 0 < w269440 p (w583020 n hn none) := by
    have := w414884 p n hn hp
    have : 0 < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hw : ∀ k, 0 ≤ w269440 p (w583020 n hn (some k)) := fun k => by
    rw [w908953]
    positivity
  have w875129 : ∀ a ∈ w855480 p n e,
      ∑ j, w269440 p (w583020 n hn (some j)) * (a (w583020 n hn (some j)) : ℝ) ≤ (e : ℝ) := by
    intro a ha
    have ha' : v957260 p 1 a = e := ha
    rw [w846341 p n hn a] at ha'
    have : 0 ≤ w269440 p (w583020 n hn none) * (a (w583020 n hn none) : ℝ) := by positivity
    linarith
  have w426507 : Set.InjOn (fun a : v174850 (w635352 n) => fun k => a (w583020 n hn (some k)))
      (w855480 p n e) := by
    intro a ha b hb hab
    have hk : ∀ k, a (w583020 n hn (some k)) = b (w583020 n hn (some k)) :=
      fun k => congrFun hab k
    have hsum : ∑ k, w269440 p (w583020 n hn (some k)) * (a (w583020 n hn (some k)) : ℝ) =
        ∑ k, w269440 p (w583020 n hn (some k)) * (b (w583020 n hn (some k)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [hk k]
    have ha' : v957260 p 1 a = e := ha
    have hb' : v957260 p 1 b = e := hb
    rw [w846341 p n hn] at ha' hb'
    have h0 : (a (w583020 n hn none) : ℝ) = b (w583020 n hn none) := by
      rw [hsum] at ha'
      exact mul_left_cancel₀ hw0.ne' (add_right_cancel (ha'.trans hb'.symm))
    ext v
    obtain ⟨o, rfl⟩ := (w583020 n hn).surjective v
    rcases o with _ | k
    · exact_mod_cast h0
    · exact hk k
  have hG : ∀ m ∈ {m : Fin (2 * n - 1) → ℕ |
      ∑ j, w269440 p (w583020 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)},
      w255329 p n hn e m ∈ w855480 p n e := by
    intro m hm
    have hm' : ∑ j, w269440 p (w583020 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) := hm
    show v957260 p 1 _ = e
    have hT : (e : ℝ) = w269440 p (w583020 n hn none) * ((e * p ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      linear_combination (e : ℝ) * (w414884 p n hn hp).symm
    rw [w855763] at hm'
    have hle : ∑ k, p ^ w962797 n k * m k ≤ e * p ^ (n - 1) := by
      rw [hT] at hm'
      exact_mod_cast le_of_mul_le_mul_left hm' hw0
    rw [w846341 p n hn, w797264]
    simp only [w422002]
    rw [w855763, Nat.cast_sub hle, hT]
    ring
  have hmono : (w855480 p n e).Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) w426507
    rintro _ ⟨a, ha, rfl⟩
    exact w875129 a ha
  refine ⟨Set.ncard_le_ncard_of_injOn (w255329 p n hn e) hG ?_ hmono,
    Set.ncard_le_ncard_of_injOn (fun a : v174850 (w635352 n) => fun k => a (w583020 n hn (some k)))
      ?_ (w426507.mono fun a ha => ha.1) (hfin.subset fun m hm => hm.1)⟩
  · intro m _ m' _ h
    funext k
    have := congrArg (fun a : v174850 (w635352 n) => a (w583020 n hn (some k))) h
    simpa [w422002] using this
  · intro a ha
    refine ⟨w875129 a ha.1, ?_⟩
    have := ha.2
    rw [w637503 p n hn] at this
    exact this

private theorem w455035 (h1 : w508259) (h2 : w409693) (n d e ν : ℕ)
    (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (hn : 1 ≤ n) (hw : ∀ j, 0 < w j)
    (hX : X.card = n) (hsum : ∑ j, w j ≤ 4) (w972985 : ∑ j ∈ X, w j ≤ 2) (he : 0 < e)
    (hν : 2 * (ν + 2) ≤ e + 4)
    (w137697 : (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
      w027890 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1) :
    {m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.Finite ∧
    (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) <
      ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
  obtain ⟨hS, hL⟩ := h1 (2 * n - 1) w X e ν hw
  have w681963 : (0 : ℝ) < e := by exact_mod_cast he
  have w369286 : (ν : ℝ) + 2 ≤ (e : ℝ) + 4 := by
    have : (2 * (ν + 2) : ℝ) ≤ e + 4 := by exact_mod_cast hν
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    linarith
  obtain ⟨hB, hC⟩ := h2 n w X ((e : ℝ) + 4) ((ν : ℝ) + 2) hn hw hX (by positivity)
    (by positivity) w369286
  obtain ⟨-, hA⟩ := h2 n w X (e : ℝ) 0 hn hw hX w681963 le_rfl w681963.le
  have hc : 0 < ((2 * n - 1).factorial : ℝ) * ∏ j, w j := by
    have := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hw j
    positivity
  have hfin : volume {u : Fin (2 * n - 1) → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4} ≠ ⊤ := by
    have : (volume {u : Fin (2 * n - 1) → ℝ |
        (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4}).toReal ≠ 0 := by
      rw [hC]
      positivity
    exact (ENNReal.toReal_ne_zero.mp this).2
  have hmono : (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + ∑ j, w j ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + ∑ j ∈ X, w j}).toReal
      ≤ (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + 4 ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + 2}).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono fun u hu => ⟨hu.1, hu.2.1⟩))
      (measure_mono fun u hu => ⟨hu.1, ?_, ?_⟩)
    · linarith [hu.2.1]
    · linarith [hu.2.2]
  have hpos : 0 < (e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) := by
    positivity
  have key : ((e : ℝ) + 4) ^ (2 * n - 1) =
      (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * (e : ℝ) ^ (2 * n - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨Set.finite_of_ncard_pos ?_, ?_⟩
  · have : (0 : ℝ) < ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
      linarith
    exact_mod_cast this
  calc (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ)
      ≤ (d : ℝ) * (((e : ℝ) + 4) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) *
          w027890 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) :=
        mul_le_mul_of_nonneg_left (hL.trans (hmono.trans hB.le)) (Nat.cast_nonneg d)
    _ = ((d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * w027890 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) *
          ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) := by
        rw [key]
        ring
    _ < 1 * ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) :=
        mul_lt_mul_of_pos_right w137697 hpos
    _ ≤ _ := by
        rw [one_mul, ← hA]
        exact hS

theorem w014236 (h1 : w508259) (h2 : w409693) : w645061 := by
  intro p _ n d e ν hn he hν w137697
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have w398848 : ∀ k, 0 < w269440 p (w583020 n hn (some k)) := fun k => by
    rw [w701497 p n hn (by linarith)]
    have : (0 : ℝ) < p := by linarith
    positivity
  obtain ⟨hfin, hlt⟩ := w455035 h1 h2 n d e ν (fun k => w269440 p (w583020 n hn (some k)))
    (w964796 n) hn w398848 (w248715 n hn) (w409730 p n hn hp)
    (w376559 p n hn hp) he hν w137697
  obtain ⟨hA, hB⟩ := w725184 p n e ν hn hfin
  have : (d : ℝ) * ((w727083 p n e ν).ncard : ℝ) < ((w855480 p n e).ncard : ℝ) := by
    calc (d : ℝ) * ((w727083 p n e ν).ncard : ℝ)
        ≤ (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, w269440 p (w583020 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
            ∑ j ∈ w964796 n, w269440 p (w583020 n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg d)
      _ < ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, w269440 p (w583020 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := hlt
      _ ≤ ((w855480 p n e).ncard : ℝ) := by exact_mod_cast hA
  exact_mod_cast this

end w439130.v447140
