module
public import P.M09698
public import P.M60352
public import P.M67785
public import P.M27969
public import P.M63204
public import P.M00916
public import P.M88786
public import P.M05841

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w028150

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.Pair

theorem w634756 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : w536022 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.w514595 sc Q₂ (w437361 g i₀ kl w202795 α))) →
    ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w437361 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
      Le (fun (p : w231710 (κ := κ) Q × w799124 𝓔 N) (D : w536022 κ m → ZMod N₁) => (p.1, w137588 p.2 D))
        (v477383.w062687 1 Prod.fst (v477383.v663963 (fun p : w231710 (κ := κ) Q × w799124 𝓔 N => w345773 1 p.1 p.2) w889345
          (w889322.v361912 fun α => (J α).tow223076.tow889322)))
        (w889322.v361912 fun α => (ζ α).tow889322) (w648824.v670591 sc 5) := by
  refine ⟨0, 4000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w526254 w594416 Q _ hQ w869645 J N₁ _ hN₁ hN₁' hsup ζ hζ
  rcases 𝓔.eq_empty_or_nonempty with w608516 | w608516
  · have w076856 : IsEmpty (w799124 𝓔 N) := ⟨fun x => by have h := x.1.2; simp [w608516] at h⟩
    refine ⟨fun D => ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩, fun A X _ => ?_⟩
    exact isEmptyElim (A (Classical.arbitrary _))
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
  have w472762 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hS.w241964 (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have w033666 : ((4000 : ℕ) : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) := by norm_num
    rw [w033666, Real.rpow_natCast] at h
    exact h
  have hcard : (Fintype.card (w536022 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hc : Fintype.card (w536022 κ m) = κ * (m + 1) := by simp [w536022, Fintype.card_prod, Fintype.card_fin]
    rw [hc]; push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.w823281
    have w532320 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have h1 := mul_le_mul hk (show (m : ℝ) + 1 ≤ Θ + 1 by linarith) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 4 := by
      have : Θ + 1 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ]
      calc Θ * (Θ + 1) ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 4 := by ring
    linarith
  have w438916 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w759729 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    obtain ⟨e, he⟩ := w608516
    have w169478 : 0 < κ := by rw [hS.w219194]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have w575353 := w526254 (⟨e, he⟩, fun _ => 0) (⟨0, w169478⟩, 0)
    have r1 := w526254 (⟨e, he⟩, fun _ => ((N - 1 : ℕ) : ZMod N)) (⟨0, w169478⟩, 0)
    simp only [w877402, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hN1 one_pos)] at w575353 r1
    push_cast [Nat.cast_sub hN1] at w575353 r1
    have hR : (N : ℝ) - 1 ≤ 2 * w223642 := by
      rw [abs_le] at w575353 r1; linarith [w575353.1, w575353.2, r1.1, r1.2]
    have w390316 : 0 ≤ w223642 := le_trans (abs_nonneg _) w575353
    have w667448 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
    have w957931 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ w857782 (by norm_num)
    have w216720 : sc.T ≤ sc.T ^ 4000 := le_self_pow₀ w857782 (by norm_num)
    have w690640 : sc.T ^ 10 ≤ N₁ * sc.T ^ 10 := le_mul_of_one_le_left (by positivity) w667448
    have w840424 : w223642 * 4 ≤ w223642 * sc.T ^ 4000 := mul_le_mul_of_nonneg_left (by linarith [sc.w487912]) w390316
    linarith [hQ i, sc.w487912]
  have w895695 : ∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (w869645 i).trans (by have := Real.rpow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.w487912]) (1 / 1000 : ℝ); linarith)
  have w348468 : (0 : ℝ) < sc.T := by linarith
  have w927355 : (10 : ℝ) ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]) w472762
  have w957931 : sc.T ^ 10 = (sc.T ^ (1 / 1000 : ℝ)) ^ 10000 := by
    rw [← Real.rpow_natCast (sc.T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul w348468.le, ← Real.rpow_natCast]
    norm_num
  have w944431 : sc.T ^ (1 / 2000 : ℝ) = √(sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w348468.le]; norm_num
  have h1 : ∀ α : w536022 κ m, Le (w648824.w549808 (Q α.2) N₁) (J α).tow223076.tow889322 (ζ α).tow889322 (w648824.v670591 sc 1) := by
    intro α
    have hq : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    obtain ⟨hA, hB, hC, hD⟩ := w324905 w927355 hq (w869645 α.2)
    have : NeZero ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ := ⟨by omega⟩
    obtain ⟨J₂⟩ := hsup α ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ (by rw [w944431]; exact hC) hB
    exact w920300.w648824.w719659 (fun _ _ => le_rfl) (J α) (J α) (by rw [w957931]; exact hA) hB J₂ (hζ α)
      (w759729 α.2) (w895695 α.2) hE.w350050
  have h2 := w920300.v477383.w361091 h1
  have w766263 := w889345 (κ := κ) (m := m) (N := N) (𝓔 := 𝓔) (Q := Q)
  set F : w889322 w (w231710 (κ := κ) Q) := w889322.v361912 fun α => (J α).tow223076.tow889322 with hF
  set f : w231710 (κ := κ) Q × w799124 𝓔 N → w231710 (κ := κ) Q := fun p => w345773 1 p.1 p.2 with hf
  let wrap : w799124 𝓔 N → (w536022 κ m → ZMod N₁) → w536022 κ m → ℕ := fun x D α =>
    if N ≤ (x.2 α).val + (D α).val then N else 0
  let w986334 : w231710 (κ := κ) Q × w799124 𝓔 N → (w536022 κ m → ZMod N₁) → w231710 (κ := κ) Q × w799124 𝓔 N := fun p D =>
    (fun α => p.1 α + ((wrap p.2 D α : ℕ) : ZMod (Q α.2)), w137588 p.2 D)
  have w463522 : N₁ ≤ N := by
    have w952356 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have : (N₁ : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w952356) hN₁
    exact_mod_cast this
  have w641086 : ∀ D, Function.Bijective fun p => w986334 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e2 : w137588 p.2 D = w137588 q.2 D := congrArg Prod.snd h
      have e1 := congrArg Prod.fst h
      have hx : p.2 = q.2 := by
        simp only [w137588, Prod.mk.injEq] at e2
        refine Prod.ext e2.1 (funext fun α => ?_)
        have := congrFun e2.2 α
        simp only [w961946] at this
        exact add_right_cancel this
      refine Prod.ext (funext fun α => ?_) hx
      have := congrFun e1 α
      simp only [w986334, hx] at this
      exact add_right_cancel this
    · set x : w799124 𝓔 N := (q.2.1, fun α => q.2.2 α - ((D α).val : ZMod N)) with w099048
      have hsx : w137588 x D = q.2 := by
        refine Prod.ext rfl (funext fun α => ?_)
        simp [x, w137588, w961946]
      refine ⟨(fun α => q.1 α - ((wrap x D α : ℕ) : ZMod (Q α.2)), x), ?_⟩
      refine Prod.ext (funext fun α => ?_) hsx
      simp [w986334]
  have w036682 : ∀ (ξ : ZMod N) (d : ZMod N₁),
      (ξ + ((d.val : ℕ) : ZMod N)).val + (if N ≤ ξ.val + d.val then N else 0) = ξ.val + d.val := by
    intro ξ d
    have hξ : ξ.val < N := ZMod.val_lt ξ
    have hd : d.val < N := lt_of_lt_of_le (ZMod.val_lt d) w463522
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp
  have hcomm : ∀ p D, f (w986334 p D) = (fun α => w648824.w549808 (Q α.2) N₁ (f p α) (D α)) := by
    intro p D
    funext α
    have hk := congrArg (fun n : ℕ => (n : ZMod (Q α.2))) (w036682 (p.2.2 α) (D α))
    push_cast at hk
    simp only [f, w986334, wrap, w345773, w137588, w961946, w877402, w648824.w549808, one_mul]
    push_cast
    linear_combination hk
  have h3 := w920300.v477383.w051597.w396166 h2 w766263 w641086 hcomm
  let w661468 : w231710 (κ := κ) Q × w799124 𝓔 N → (w536022 κ m → ZMod N₁) → w231710 (κ := κ) Q × w799124 𝓔 N := fun p D =>
    (p.1, w137588 p.2 D)
  have hshift : ∀ D : w536022 κ m → ZMod N₁, Function.Bijective fun x : w799124 𝓔 N => w137588 x D := by
    intro D
    refine ⟨fun x y h => ?_, fun y => ⟨(y.1, fun α => y.2 α - ((D α).val : ZMod N)), ?_⟩⟩
    · simp only [w137588, Prod.mk.injEq] at h
      refine Prod.ext h.1 (funext fun α => ?_)
      have := congrFun h.2 α
      simp only [w961946] at this
      exact add_right_cancel this
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [w137588, w961946]
  have w144428 : ∀ D, Function.Bijective fun p => w661468 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      exact Prod.ext e1 ((hshift D).1 e2)
    obtain ⟨x, hx⟩ := (hshift D).2 q.2
    exact ⟨(q.1, x), Prod.ext rfl hx⟩
  set τ : ℝ := (Fintype.card (w536022 κ m) : ℝ) * N₁ / N with w357142
  have w551961 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by
    have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [w357142, div_le_one w595136]
    calc (Fintype.card (w536022 κ m) : ℝ) * N₁ ≤ sc.T ^ 10 * N₁ :=
          mul_le_mul_of_nonneg_right (hcard.trans (w472762.trans w438916)) (Nat.cast_nonneg _)
      _ ≤ N := by linarith [hN₁]
  have hτ : (((Finset.univ.filter fun p : (w231710 (κ := κ) Q × w799124 𝓔 N) × (w536022 κ m → ZMod N₁) =>
      w661468 p.1 p.2 ≠ w986334 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card (w231710 (κ := κ) Q × w799124 𝓔 N) * Fintype.card (w536022 κ m → ZMod N₁))) := by
    classical
    have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hα : ∀ α : w536022 κ m, ((Finset.univ.filter fun q : (w231710 (κ := κ) Q × w799124 𝓔 N) × (w536022 κ m → ZMod N₁) =>
        N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) ≤
        N₁ * (Fintype.card (w231710 (κ := κ) Q × w799124 𝓔 N) * Fintype.card (w536022 κ m → ZMod N₁)) / N := by
      intro α
      have h := w847430 N N₁ (fun q : (w231710 (κ := κ) Q × w799124 𝓔 N) × (w536022 κ m → ZMod N₁) => q.1.2.2 α)
        (fun q => (q.2 α).val) (fun q => (ZMod.val_lt _).le)
        (fun t q => ((q.1.1, (q.1.2.1, q.1.2.2 + Pi.single α t)), q.2)) ?_ ?_ (fun _ _ => rfl)
      · rw [Fintype.card_prod] at h
        rw [le_div_iff₀ w595136]
        have h' := (Nat.cast_le (α := ℝ)).mpr h
        push_cast at h'
        linarith
      · intro t
        refine ⟨fun a b h => ?_, fun b => ⟨((b.1.1, (b.1.2.1, b.1.2.2 - Pi.single α t)), b.2), ?_⟩⟩
        · simp only [Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext (Prod.ext h.1.1 (Prod.ext h.1.2.1 h.1.2.2)) h.2
        · simp
      · intro t q; simp
    have hsub : (Finset.univ.filter fun p : (w231710 (κ := κ) Q × w799124 𝓔 N) × (w536022 κ m → ZMod N₁) =>
        w661468 p.1 p.2 ≠ w986334 p.1 p.2) ⊆ Finset.univ.biUnion fun α : w536022 κ m =>
        Finset.univ.filter fun q : (w231710 (κ := κ) Q × w799124 𝓔 N) × (w536022 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hq ⊢
      refine Classical.byContradiction fun hc => hq (Prod.ext (funext fun α => ?_) rfl)
      simp [w661468, w986334, wrap, show ¬ N ≤ (q.1.2.2 α).val + (q.2 α).val from fun h => hc ⟨α, h⟩]
    have h1 : ((Finset.univ.filter fun p : (w231710 (κ := κ) Q × w799124 𝓔 N) × (w536022 κ m → ZMod N₁) =>
        w661468 p.1 p.2 ≠ w986334 p.1 p.2).card : ℝ) ≤ ∑ α : w536022 κ m,
        ((Finset.univ.filter fun q : (w231710 (κ := κ) Q × w799124 𝓔 N) × (w536022 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (h1.trans (Finset.sum_le_sum fun α _ => hα α)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w357142]
    ring
  have w220706 : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hcard.trans w472762
  have w269173 := w920300.w648824.w992261 hE.w350050 w220706 (fun α => w895695 α.2) J le_rfl
  have hM := w920300.v477383.w892367 w766263 w269173
  have h4 := w920300.v477383.w629013 h3 w144428 w551961 hτ1 (by convert hτ) hM
  have h5 := w920300.v477383.w051597.w076592 (w := w) (Δ := w536022 κ m → ZMod N₁) w144428 1
    (Prod.fst : w231710 (κ := κ) Q × w799124 𝓔 N → w231710 (κ := κ) Q) (fun _ _ => rfl)
  have w911673 := w920300.v477383.v637389 h4 h5
  have hn1 : v477383.w623087 (v477383.add (v477383.v663963 f w766263 F) (v477383.w062687 1 Prod.fst v477383.v665726))
      (v477383.w062687 1 Prod.fst (v477383.v663963 f w766263 F)) 0 := by
    intro X _
    simp [v477383.add, w889322.w883630, v477383.w062687, v477383.v665726, w305512]
  have hn2 : v477383.w623087 (v477383.add (w889322.v361912 fun α => (ζ α).tow889322) v477383.v665726) (w889322.v361912 fun α => (ζ α).tow889322) 0 := by
    intro X _
    simp [v477383.add, w889322.w883630, v477383.v665726, w360789]
  have h7 := w920300.v477383.w958393 (w920300.v477383.w257263 w911673 hn1) hn2
  refine ⟨h7.1, fun A X w611673 => (h7.2 A X w611673).trans ?_⟩
  have he1 : 0 ≤ w648824.v670591 sc 1 := by unfold w648824.v670591; positivity
  have hsum : √(∑ _α : w536022 κ m, w648824.v670591 sc 1 ^ 2) = w648824.v670591 sc 1 * √(Fintype.card (w536022 κ m) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he1, mul_comm]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hu : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w133335 : τ ≤ sc.T ^ (-9 : ℝ) := by
    have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have w574867 : sc.T ^ (-9 : ℝ) * sc.T ^ 10 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_add w404670]; norm_num
    rw [w357142, div_le_iff₀ w595136]
    have w832989 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    have hp : 0 ≤ sc.T ^ (-9 : ℝ) := Real.rpow_nonneg w404670.le _
    calc (Fintype.card (w536022 κ m) : ℝ) * N₁ ≤ sc.T * N₁ :=
          mul_le_mul_of_nonneg_right (w220706.trans hu) w832989
      _ = sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) := by
          rw [show sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) = (sc.T ^ (-9 : ℝ) * sc.T ^ 10) * N₁ by ring, w574867]
      _ ≤ sc.T ^ (-9 : ℝ) * N := mul_le_mul_of_nonneg_left hN₁ hp
  have hS : ∑ α : w536022 κ m, Real.log (Q α.2) ≤ sc.T := by
    calc ∑ α : w536022 κ m, Real.log (Q α.2) ≤ ∑ _α : w536022 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => w895695 α.2
      _ = (Fintype.card (w536022 κ m) : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right w220706 (Real.rpow_nonneg w404670.le _)
      _ = sc.T ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hfin := w584353 hE.w350050 w220706 w551961 w133335 hS
  rw [hsum]
  linarith

end w920300.Filter.w028150
