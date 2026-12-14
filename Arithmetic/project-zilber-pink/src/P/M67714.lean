import P.M03775
import P.M86607
import P.M25899
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix Finset Polynomial w581521.L Module NumberField H IntermediateField
variable {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ}
theorem w761890 (k : ℕ) : w399838.Y.w213904 (w399838.Y.w943200 k) (w399838.Y.v836415 1) w399838.Y.w943200 fun (K : ℕ) => ∀ S : Finset ℂ, S.card ≤ k → ∃ w : ℂ → ℤ, (∀ b, w b ∈ I K) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c :=
  ⟨8 ^ 4 ^ k, w399838.w607228.w440808 k⟩
theorem w110906 (wr : w074782) (D : w063846) : w399838.Y.w213904 (w399838.Y.w943200 D) (w399838.Y.v836415 2) w399838.Y.w943200 fun c => ∀ 𝔱 x π, w871026 D 𝔱 x → w071842 𝔱 π → ∃ h E, w351293 D.L c h E ∧ E 0 = w770129 ℂ π := by
  classical
  refine (w761890 (D.n + 1)).v817128 fun c hc 𝔱 x π mt ⟨p1, p2, w042049⟩ => ?_
  obtain ⟨t, m, l⟩ := (wr D 𝔱 x mt).2
  have w085426 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a u b v => (mt.2 b).1 v a u
  have s := w048642 (connectedComponentIn_subset _ _ mt.1.1) (w618419 mt.1.2.2 fun a u => w085426 a u _ m)
  have pc := congrArg (w770129 ℂ) (w042049 _ m)
  have w075445 := w092314 (L := D.L) ℂ (w684624 t)
  have hU := w085426 _ m
  generalize ad D.L ℚ (w684624 t) = A at s l pc w075445 hU
  have h := (w084669 s).mono (insert_erase_subset 0 _)
  have w575353 : ∀ b ∈ (w025910 A).erase 0, ∃ v ≠ 0, w770129 ℂ A *ᵥ v = b • v := fun b u => w583687 (mem_of_mem_erase u)
  have c1 := pred_card_le_card_erase (s := w025910 A) (a := 0)
  have c0 := (card_erase_le (a := 0)).trans (w973350 (A := A))
  have n0 := notMem_erase 0 (w025910 A)
  rw [← w534568 s] at l
  generalize (w025910 A).erase 0 = T at h w575353 c1 c0 n0
  obtain ⟨w, w682809, hw⟩ := hc (insert 0 T) ((card_insert_le _ _).trans (by omega))
  have z0 := mem_insert_self 0 T
  have w579066 : w 0 = 0 := by simpa using (hw 0 z0 0 z0 0 z0).1 (add_zero _)
  have wi : ∀ a ∈ insert 0 T, ∀ b ∈ insert 0 T, w a = w b → a = b := fun a u b v e => by
    simpa using (hw a u 0 z0 b v).2 (by rw [w579066, add_zero, e])
  have le : ∀ b, w770129 ℂ A * v780494 (insert 0 T) A b = b • v780494 _ A b := fun b => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, h.w648953, smul_mulVec])
  have R : w452652 (w770129 ℂ A) (insert 0 T) id (v780494 (insert 0 T) A) := ⟨fun _ _ => id, h.v122109, le, fun b => by
    have := ((commute_X (Lagrange.basis (insert 0 T) id b)).map (aeval (w770129 ℂ A))).eq
    rw [aeval_X] at this
    exact this.symm.trans (le b)⟩
  let V : M D.n ℚ → ℂ → Submodule ℂ (Fin D.n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (w770129 ℂ g)) (b • LinearMap.id)
  have w575652 : ∀ g b v, v ∈ V g b ↔ w770129 ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have tt : ∑ b ∈ insert 0 T, finrank ℂ (V A b) = D.n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.v122109
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.w648953 b, fun v => w229541 m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ T, 1 ≤ finrank ℂ (V A b) := fun b m =>
    let ⟨v, v0, e⟩ := w575353 b m; finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, fun z => v0 (congrArg Subtype.val z)⟩
  have s1 := sum_le_sum r1
  have u1 : finrank ℚ 𝔱 ≤ finrank ℂ ↥(V A 0 ⊓ V π 1) := w768924 fun a m => ⟨(w575652 _ _ _).2 (by
    rw [w644251, hU a m, zero_smul]; exact funext fun _ => map_zero _), (w575652 _ _ _).2 (by rw [w644251, p2 a m, one_smul])⟩
  have w780697 := Submodule.finrank_mono (inf_le_left (a := V A 0) (b := V π 1))
  have c2 := card_eq_sum_ones T
  rw [sum_insert n0] at tt
  have e0 : v780494 (insert 0 T) A 0 = w770129 ℂ π := by
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := V A 0) (b := V π 1)) (by omega)
    rw [map_mul, map_mul] at pc
    refine Eq.trans (mulVec_injective (funext fun v => ?_)) ((R.v473848 pc 0).trans (mulVec_injective (funext fun v => ?_)))
    · rw [← mulVec_mulVec, (w575652 _ _ _).1 (this.ge (h.w648953 0 v)).2, one_smul]
    · rw [← mulVec_mulVec, w229541 z0 (by rw [mulVec_mulVec, ← map_mul, show A * π = 0 from mulVec_injective (funext fun z => by
        rw [← mulVec_mulVec, hU _ (p1 z),  zero_mulVec]), map_zero, zero_mulVec, zero_smul])]
  obtain ⟨δ, d1⟩ : ∃ δ, ∀ b ∈ insert 0 T, δ * v780494 (insert 0 T) A b = (w b : ℂ) • v780494 (insert 0 T) A b :=
    ⟨∑ b ∈ insert 0 T, (w b : ℂ) • v780494 _ A b, fun b u => by
      rw [sum_mul, sum_eq_single_of_mem b u fun a _ z => by rw [smul_mul_assoc, R.w132357 z, smul_zero], smul_mul_assoc, R.v252668]⟩
  have d2 := R.v473848 (κ := δ) (R.ext fun b u => by rw [mul_assoc, mul_assoc, le, d1 b u, mul_smul_comm, mul_smul_comm, le, d1 b u, smul_comm])
  have d3 : ∀ b ∈ insert 0 T, ∀ v, w770129 ℂ A *ᵥ v = b • v → δ *ᵥ v = (w b : ℂ) • v := fun b u v e => by
    rw [← w229541 u e, mulVec_mulVec, d1 b u, smul_mulVec]
  obtain ⟨y, rfl⟩ := w492796 D.mem (δ := δ) (h.ext (f := w447472 D.L ℂ ∘ₗ toLin' δ)
    (f' := (LinearMap.mulLeft ℂ δ - LinearMap.mulRight ℂ δ) ∘ₗ w447472 D.L ℂ) fun a w845128 u w012213 => mulVec_injective (funext (h.ext
      (f := toLin' (ad D.L ℂ (δ *ᵥ u))) (f' := toLin' (δ * ad D.L ℂ u - ad D.L ℂ u * δ)) fun b w841755 v ev => by
        have e : w770129 ℂ A *ᵥ ad D.L ℂ u *ᵥ v = (a + b) • ad D.L ℂ u *ᵥ v := by
          rw [w075445] at w012213 ev ⊢
          rw [v511422, w012213, ev, w758509, smul_mulVec, mulVec_smul, add_smul]
        rw [toLin'_apply, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d3 a w845128 u w012213, d3 b w841755 v ev, w758509, smul_mulVec,
          mulVec_smul]
        by_cases z : ad D.L ℂ u *ᵥ v = 0
        · simp [z]
        · rw [d3 _ (h.v509008 e z) _ e, ← (hw a w845128 b w841755 _ (h.v509008 e z)).1 rfl, Int.cast_add, add_smul, add_sub_cancel_right])))
  have fb : ∀ b ∈ insert 0 T, ∑ a ∈ insert 0 T with w a = w b, v780494 (insert 0 T) A a = v780494 _ A b := fun b u =>
    sum_eq_single_of_mem b (mem_filter.2 ⟨u, rfl⟩) fun a v z => absurd (wi a (mem_filter.1 v).1 b u (mem_filter.1 v).2) z
  have w085608 := (fb 0 z0).trans e0
  rw [w579066] at w085608
  refine ⟨y, fun i => ∑ a ∈ insert 0 T with w a = i, v780494 (insert 0 T) A a, ⟨⟨Int.cast_injective,
    (sum_fiberwise_of_maps_to (fun b _ => w682809 b) _).trans h.v122109, fun i => ?_, fun i => ?_⟩, fun i z => ?_, fun a => ?_⟩, w085608⟩
  · rw [mul_sum, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ d1 a (mem_filter.1 v).1
  · rw [sum_mul, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ (d2 a).symm.trans (d1 a (mem_filter.1 v).1)
  · by_cases o : ∃ b ∈ insert 0 T, w b = i
    swap
    · rw [filter_false_of_mem fun b u e => o ⟨b, u, e⟩]
      simp
    obtain ⟨b, u, rfl⟩ := o
    have m := (mem_insert.1 u).resolve_left fun e => z (e ▸ w579066)
    obtain ⟨v, -, k⟩ := finrank_eq_one_iff'.1 ((sum_eq_sum_iff_of_le r1).1 (by omega) b m).symm
    choose r hr using fun a => k ⟨_, h.w648953 b (Pi.single a 1)⟩
    have : ∀ a a', v780494 (insert 0 T) A b a a' = r a' * v.1 a := fun a a' => by simpa using (congrFun (congrArg Subtype.val (hr a')) a).symm
    intro a a' b b'
    rw [fb _ u, this, this, this, this]
    ring
  · rw [w085608, show (w770129 ℂ π)ᵀ a = algebraMap ℚ ℂ ∘ (π *ᵥ Pi.single a 1) by rw [mulVec_single_one]; rfl, ← w092314, ← map_mul,
      show _ * π = 0 from mulVec_injective (funext fun z => by rw [← mulVec_mulVec, w085426 _ (p1 _) _ (p1 z), zero_mulVec]), map_zero]
end w581521.w380013.A
