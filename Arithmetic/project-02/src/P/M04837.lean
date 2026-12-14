import P.M26430
import P.M44677

noncomputable section

namespace w439130.w902588

namespace w715355

open Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {n m : ℕ}

omit [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] in
theorem w880087 {α : Type} (g : α → α) (x : Fin n → α) (a : Fin m → α) (i : Fin (n + m)) :
    g (Fin.append x a i) = Fin.append (fun i => g (x i)) (fun j => g (a j)) i := by
  induction i using Fin.addCases <;> simp

theorem v594036 (x : Fin n → Ω) (a : Fin m → Ω) (k : Fin n → V) (c : Fin m → V) :
    ∑ i, Fin.append x a i • Fin.append k c i = ∑ i, x i • k i + ∑ j, a j • c j := by
  simp [Fin.sum_univ_add]

theorem w582478 {k : Fin n → V} {S : Submodule Ω V} (hk : Submodule.span Ω (Set.range k) = S)
    (i : Fin n) : k i ∈ S :=
  hk ▸ Submodule.subset_span ⟨i, rfl⟩

theorem w714527 (b : Valuation Ω ℝ≥0) (x : Fin n → Ω) (a : Fin m → Ω) :
    (Finset.univ.sup fun i => b (Fin.append x a i)) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i => simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (x i)) (Finset.mem_univ i))
    | right j => simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.castAdd m i))
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.natAdd n j))

theorem w428060 (b : Valuation Ω ℝ≥0) : (Finset.univ.sup fun i => b ((0 : Fin n → Ω) i)) = 0 :=
  le_antisymm (Finset.sup_le fun i _ => by simp) (by positivity)

theorem w478677 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e₀ : Fin n → V} {e₁ : Fin m → V}
    (h : w430315 b ν (Fin.append e₀ e₁)) : w430315 b ν e₀ := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [v594036, w714527, w428060] at h1
  simpa using h1

theorem w662522 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (a : Fin m → Ω) {v : V} (w573381 : v ∈ W) (hf : f v = ∑ j, a j • f (c j)) :
    ∃ x : Fin n → Ω, v = ∑ i, Fin.append x a i • Fin.append k c i := by
  have hm : v - ∑ j, a j • c j ∈ Submodule.span Ω (Set.range k) := by
    rw [hk]
    refine Submodule.mem_inf.mpr ⟨W.sub_mem w573381 (W.sum_mem fun j _ => W.smul_mem _ (hc j)), ?_⟩
    simp [LinearMap.mem_ker, map_sub, map_sum, map_smul, hf]
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hm
  exact ⟨x, by rw [v594036, hx, sub_add_cancel]⟩

theorem w178894 (ν : V → ℝ≥0) {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W) (a : Fin m → Ω) :
    v687809 ν f W (∑ j, a j • f (c j)) =
      sInf (Set.range fun x : Fin n → Ω => ν (∑ i, Fin.append x a i • Fin.append k c i)) := by
  have w074345 : ∀ i, k i ∈ W := fun i => (Submodule.mem_inf.mp (w582478 hk i)).1
  have w532320 : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (w582478 hk i)).2
  unfold v687809
  congr 1
  ext s
  constructor
  · rintro ⟨v, w573381, hfv, rfl⟩
    obtain ⟨x, rfl⟩ := w662522 hk hc a w573381 hfv
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [v594036]
      exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (w074345 i)) (W.sum_mem fun j _ => W.smul_mem _ (hc j))
    · simp [v594036, map_add, map_sum, map_smul, w532320]

theorem w195937 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : w430315 b ν (Fin.append k c)) : w430315 b (v687809 ν f W) fun j => f (c j) := by
  intro a
  show v687809 ν f W (∑ j, a j • f (c j)) = _
  rw [w178894 ν hk hc a]
  have h' : ∀ x : Fin n → Ω, ν (∑ i, Fin.append x a i • Fin.append k c i) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := fun x => by
    rw [h, w714527]
  simp_rw [h']
  apply IsLeast.csInf_eq
  refine ⟨⟨0, by dsimp only; rw [w428060]; exact max_eq_right (by positivity)⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_sup_right

theorem v059528 (f : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    ∃ (n m : ℕ) (k : Fin n → V) (c : Fin m → V),
      Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f ∧ LinearIndependent Ω k ∧ (∀ j, c j ∈ W) ∧
        LinearIndependent Ω (fun j => f (c j)) ∧ Submodule.span Ω (Set.range fun j => f (c j)) = W.map f := by
  have : FiniteDimensional Ω (W ⊓ LinearMap.ker f : Submodule Ω V) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨w578897, w053627⟩ := w621096 (W ⊓ LinearMap.ker f)
  obtain ⟨hy1, hy2⟩ := w621096 (W.map f)
  choose c w673740 hcf using fun j => Submodule.mem_map.mp (w936693 (W.map f) j)
  have he : (fun j => f (c j)) = v929462 (W.map f) := funext hcf
  exact ⟨_, _, v929462 (W ⊓ LinearMap.ker f), c, w053627, w578897, w673740, he ▸ hy1, he ▸ hy2⟩

theorem w547746 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hki : LinearIndependent Ω k)
    (hci : LinearIndependent Ω fun j => f (c j)) : LinearIndependent Ω (Fin.append k c) := by
  have w532320 : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (w582478 hk i)).2
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [← Fin.append_castAdd_natAdd (f := g), v594036] at hg
  have h1 : ∑ j, g (Fin.natAdd n j) • f (c j) = 0 := by
    simpa [map_sum, map_smul, w532320] using congrArg f hg
  have h2 := Fintype.linearIndependent_iff.mp hci _ h1
  have h3 : ∑ i, g (Fin.castAdd m i) • k i = 0 := by simpa [h2] using hg
  have h4 := Fintype.linearIndependent_iff.mp hki _ h3
  induction i using Fin.addCases with
  | left i => exact h4 i
  | right j => exact h2 j

theorem w914683 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hs : Submodule.span Ω (Set.range fun j => f (c j)) = W.map f) :
    Submodule.span Ω (Set.range (Fin.append k c)) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => simpa using (Submodule.mem_inf.mp (w582478 hk i)).1
    | right j => simpa using hc j
  · intro v w573381
    have hfv : f v ∈ Submodule.span Ω (Set.range fun j => f (c j)) := hs ▸ Submodule.mem_map_of_mem w573381
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hfv
    obtain ⟨x, rfl⟩ := w662522 hk hc a w573381 ha.symm
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem v121621 {r : ℕ} {e : Fin r → V} (g : Matrix (Fin r) (Fin r) Ω)
    (h : LinearIndependent Ω fun i => ∑ j, g i j • e j) : g.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw
  funext i
  refine Fintype.linearIndependent_iff.mp h w ?_ i
  calc ∑ i, w i • ∑ j, g i j • e j = ∑ j, (Matrix.vecMul w g) j • e j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [hw0]

theorem w916692 (hN : w041818) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'}
    {W : Submodule Ω V} {e₀ k : Fin n → V} {e₁ c : Fin m → V}
    (he₀ : Submodule.span Ω (Set.range e₀) = W ⊓ LinearMap.ker f)
    (he : Submodule.span Ω (Set.range (Fin.append e₀ e₁)) = W) (w041700 : w430315 b ν (Fin.append e₀ e₁))
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hi : LinearIndependent Ω (Fin.append k c)) :
    w553964 (w907786 Ω ν (Fin.append k c)) = w553964 (w907786 Ω ν k) + w553964 (w907786 Ω (v687809 ν f W) fun j => f (c j)) := by
  have he0 : ∀ i, f (e₀ i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (w582478 he₀ i)).2
  have he1 : ∀ j, e₁ j ∈ W := fun j => by simpa using w582478 he (Fin.natAdd n j)
  choose g₁ hg₁ using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show k i ∈ Submodule.span Ω (Set.range e₀) from he₀ ▸ w582478 hk i)
  choose g₂ hg₂ using fun j => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show c j ∈ Submodule.span Ω (Set.range (Fin.append e₀ e₁)) from he ▸ hc j)
  let h : Matrix (Fin m) (Fin m) Ω := Matrix.of fun j l => g₂ j (Fin.natAdd n l)
  let G : Matrix (Fin (n + m)) (Fin (n + m)) Ω := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of g₁) 0 (Matrix.of fun j l => g₂ j (Fin.castAdd m l)) h)
  have hG : Fin.append k c = fun i => ∑ l, G i l • Fin.append e₀ e₁ l := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [G, Fin.sum_univ_add, ← hg₁ i]
    | right j => simp [G, h, Fin.sum_univ_add, ← hg₂ j]
  have v1 : w907786 Ω ν k = b (Matrix.of g₁).det := by
    rw [← (hN Ω V V' b).w267048 ν n e₀ (Matrix.of g₁) (w478677 w041700)]
    congr 1
    funext i
    exact (hg₁ i).symm
  have v2 : w907786 Ω (v687809 ν f W) (fun j => f (c j)) = b h.det := by
    rw [← (hN Ω V' V' b).w267048 (v687809 ν f W) m (fun j => f (e₁ j)) h (w195937 he₀ he1 w041700)]
    congr 1
    funext j
    rw [← hg₂ j, map_sum, Fin.sum_univ_add]
    simp [h, map_smul, he0]
  have v3 : w907786 Ω ν (Fin.append k c) = b G.det := by
    rw [hG]
    exact (hN Ω V V' b).w267048 ν (n + m) (Fin.append e₀ e₁) G w041700
  have w557112 : G.det = (Matrix.of g₁).det * h.det := by
    simp only [G, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have w736210 : G.det ≠ 0 := v121621 G (hG ▸ hi)
  rw [w557112] at w736210
  rw [v1, v2, v3, w557112, map_mul, w309752]
  · exact (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul w736210)
  · exact (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul w736210)

end Local

section w854257

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {n m : ℕ}

theorem w450333 {N : v752461 L t} {ν : w267866 L t → V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : v801307 N ν (Fin.append k c)) :
    v801307 N (fun b => v687809 (ν b) f W) fun j => f (c j) := by
  intro γ b b' w495259 a
  show v687809 (ν b') f W (∑ j, a j • f (c j)) = v687809 (ν b) f W (∑ j, γ (a j) • f (c j))
  rw [w178894 (ν b') hk hc a, w178894 (ν b) hk hc fun j => γ (a j)]
  congr 1
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ (x i), ?_⟩
    dsimp only
    rw [h γ b b' w495259 (Fin.append x a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [w880087 (⇑γ) x a i])
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ.symm (x i), ?_⟩
    dsimp only
    rw [h γ b b' w495259 (Fin.append _ a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [w880087 (⇑γ) (fun i => γ.symm (x i)) a i]; simp)

end w854257

end w715355

open Module w715355

theorem w439897 : w797761 := by
  intro hN hM hSub w109318 _ L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν f W hW
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hW
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨n, m, k, c, hk, hki, hc, hfi, w596599⟩ := v059528 f W
  have hi := w547746 hk hki hfi
  have hs := w914683 hk hc w596599
  have w752705 : w092911 ν (Submodule.span Ω (Set.range (Fin.append k c))) := by rw [hs]; exact hW
  obtain ⟨hA1, hA2, ⟨N, w271105⟩, w848249⟩ := w109318 L Ω t hB V V' V'' ν _ _ w752705 hi
  have hq : w092911 (fun b => v687809 (ν b) f W) (W.map f) := by
    refine ⟨fun b => ((hN Ω V V' b.1).w799526 (ν b) f W (hW.1 b)).1, N, m, fun j => f (c j), w596599,
      w450333 hk hc w271105, ?_⟩
    obtain ⟨a, ha, hp⟩ := w848249
    exact ⟨a, ha, fun b hb => w195937 hk hc (hp b hb)⟩
  refine ⟨hq, ?_⟩
  have hK : w092911 ν (Submodule.span Ω (Set.range k)) := by
    rw [hk]; exact hSub L Ω t hB V V' V'' ν W _ hW inf_le_left
  have hq' : w092911 (fun b => v687809 (ν b) f W) (Submodule.span Ω (Set.range fun j => f (c j))) := by
    rw [w596599]; exact hq
  obtain ⟨hK1, hK2, -⟩ := w109318 L Ω t hB V V' V'' ν n k hK hki
  obtain ⟨w146387, w376242, -⟩ := w109318 L Ω t hB V' V' V' (fun b => v687809 (ν b) f W) m _ hq' hfi
  have w167635 : (fun b : w267866 L t => w553964 (w907786 Ω (ν b) (Fin.append k c))) =
      (fun b => w553964 (w907786 Ω (ν b) k)) + fun b => w553964 (w907786 Ω (v687809 (ν b) f W) fun j => f (c j)) := by
    funext b
    obtain ⟨r, s, e₀, e₁, h₀, h₁, w041700⟩ := (hN Ω V V' b.1).sub (ν b) W (W ⊓ LinearMap.ker f) (hW.1 b) inf_le_left
    have hr1 := v885827.v596929 (w478677 w041700) h₀
    have w367731 : finrank Ω ↥(W ⊓ LinearMap.ker f) = n := by
      rw [← hk, finrank_span_eq_card hki, Fintype.card_fin]
    have hs1 := v885827.v596929 w041700 h₁
    have w344415 : finrank Ω W = n + m := by
      rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
    have hrn : r = n := by omega
    have w387345 : s = m := by omega
    subst hrn w387345
    exact w916692 hN h₀ h₁ w041700 hk hc hi
  have e1 : w180682 ν W = v463997 fun b : w267866 L t => w553964 (w907786 Ω (ν b) (Fin.append k c)) := by
    rw [← hA2, hs]
  have e2 : w180682 ν (W ⊓ LinearMap.ker f) = v463997 fun b : w267866 L t => w553964 (w907786 Ω (ν b) k) := by
    rw [← hK2, hk]
  have w694113 : w180682 (fun b => v687809 (ν b) f W) (W.map f) =
      v463997 fun b : w267866 L t => w553964 (w907786 Ω (v687809 (ν b) f W) fun j => f (c j)) := by
    rw [← w376242, w596599]
  rw [e1, e2, w694113, w167635, (hM L Ω t hB).w327158.add _ _ hK1 w146387]
  ring

end w439130.w902588
