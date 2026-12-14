import P.M06234

noncomputable section

namespace w439130.w618655

open Module w902588 w848704 w893729 w696968
open w893729.v425721 (w691979)
open scoped Classical

namespace w407809

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem w910801 (hM : w476863 L τ) (S : Finset Ω) : w181039 fun b : w267866 L τ => ∀ a ∈ S, a ≠ 0 → b.1 a = 1 := by
  refine Finset.induction_on S ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩ fun c S _ ih => ?_
  have hc : w181039 fun b : w267866 L τ => c ≠ 0 → b.1 c = 1 := by
    by_cases h : c = 0
    · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
    · exact ⟨c, h, fun _ hb _ => hb⟩
  obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
  exact ⟨w, hw, fun b hb => (Finset.forall_mem_insert _ _ _).2 (hw' b hb)⟩

theorem w243836 (hM : w476863 L τ) {I : Type} [Finite I] (s : I → Ω) :
    v114827 fun b : w267866 L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := by
  have := Fintype.ofFinite I
  have mem : ∀ i, s i ∈ Finset.univ.image s := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (Finset.univ.image s)
  refine ⟨⟨N, fun b b' h => congrArg Real.log (iSup_congr fun i => by rw [h _ (hN _ (mem i))])⟩, ?_⟩
  obtain ⟨w, hw, hw'⟩ := w910801 hM (Finset.univ.image s)
  refine ⟨w, hw, fun b hb => ?_⟩
  show Real.log _ = 0
  rcases isEmpty_or_nonempty I with h | h
  · simp
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => (b.1 (s i) : ℝ))
    rw [← hi]
    by_cases h0 : s i = 0
    · simp [h0]
    · simp [hw' b hb _ (mem i) h0]

theorem w277820 (hM : w476863 L τ) {I J : Type} [Finite I] [Finite J] (s : I → Ω) (t : J → Ω) {c : ℝ} (hc : 0 < c)
    (f : w267866 L τ → ℝ) (e : ∀ b, c * f b = Real.log (⨆ i, (b.1 (s i) : ℝ)) - Real.log (⨆ i, (b.1 (t i) : ℝ)))
    (h : 0 ≤ v463997 f) : v858588 L τ t ≤ v858588 L τ s := by
  have sf : v114827 f := by
    have := hM.map₂ (fun x y => c⁻¹ * (x - y)) _ _ (by simp) (w243836 hM s) (w243836 hM t)
    simpa only [← e, inv_mul_cancel_left₀ hc.ne'] using this
  have sc : v114827 (c • f) := hM.map₂ (fun x _ => c * x) f f (by simp) sf sf
  have h1 := hM.w327158.add _ _ sc (w243836 hM t)
  have e2 : (c • f + fun b : w267866 L τ => Real.log (⨆ i, (b.1 (t i) : ℝ))) =
      fun b : w267866 L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := funext fun b => by simp [e]
  rw [e2, hM.w327158.smul _ _ sf] at h1
  unfold v858588
  rw [h1]
  exact le_add_of_nonneg_left (mul_nonneg hc.le h)

theorem v233583 {c : ℕ} {ε h u : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) (hu : u ≤ c * (h + 1)) :
    u / ((c * ⌈ε⁻¹⌉₊ : ℕ) + 1) ≤ ε * h + c := by
  have h1 : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    simpa [hε.ne'] using mul_le_mul_of_nonneg_left (Nat.le_ceil ε⁻¹) hε.le
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ ⌈ε⁻¹⌉₊ := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hh)
  have h3 := mul_nonneg hε.le hh
  have h4 := mul_nonneg hc (mul_nonneg hc hk)
  nlinarith

end w407809

open w407809 in
theorem w604204 : w276543 := by
  intro w057948 hP w105017 D w062698 A w649543 hA P _ V κ _ a R w872919 w214359 thin f ε ⟨I, J, S, T, n, w482155, hS, hT, hf⟩ w394478
  have := hS.1.1
  have := hT.1.1
  have hQ : w577411 V (fun π => I π ⊕ J π) fun π τ => Sum.elim (S π τ) (T π τ) := ⟨hS.1.v078602 hT.1,
    A.elim (P := Σ π, I π ⊕ J π) (V := fun p => V p.1) (I := fun p => I p.1) (J := fun p => J p.1)
      (f := fun p τ => Sum.elim (S p.1 τ) (T p.1 τ)) (fun p => p.2)
      (fun _ _ ρ w166630 i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hS.2 (w166630.v754757.w734068 _))
      (fun _ _ ρ w166630 i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hT.2 (w166630.v754757.w734068 _))⟩
  obtain ⟨c, w525304, hc⟩ := hA P V κ a R w872919 w214359 thin _ _ hQ
  obtain ⟨C, w225942, hC⟩ := w649543 P I J _ (fun π => c π * ⌈(ε π)⁻¹⌉₊) hS.1 hT.1 (w031553 D w062698 w214359 hQ) (w525304.mul w394478.v365686)
  refine ⟨fun π => c π + |C π|, w525304.v508012.w896357 w225942.v146156, fun π hε hm σ y hy E _ _ _ X hE => ?_⟩
  have hn : (0 : ℝ) < n π + 1 := by positivity
  have w160708 : ∀ {k : Type} [Field k] (x : V π → k) (v v' : AbsoluteValue k ℝ), (n π + 1) * f π ⟨k, x, v⟩ =
      Real.log (⨆ i, v (S π ⟨k, x, v'⟩ i)) - Real.log (⨆ i, v (T π ⟨k, x, v'⟩ i)) := fun x v v' =>
    (hf π _).2.2.trans (congrArg₂ _ (congrArg _ (iSup_congr fun i => congrArg v (v255836 hS π x _ _ i)))
      (congrArg _ (iSup_congr fun i => congrArg v (v255836 hT π x _ _ i))))
  let s : I π → w687479 := S π ⟨w687479, y, .trivial⟩
  let t : J π → w687479 := T π ⟨w687479, y, .trivial⟩
  have s0 : s ≠ 0 := (hf π ⟨w687479, y, .trivial⟩).1
  have t0 : t ≠ 0 := (hf π ⟨w687479, y, .trivial⟩).2.1
  have h1 := hC π (by
    rintro L τ hτ s - t - ⟨x, hx, e⟩
    obtain rfl : s = S π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inl i)
    obtain rfl : t = T π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inr i)
    exact w277820 (w057948.mean L ℂ τ hτ) _ _ hn _ (fun b => w160708 x (w691979 b.1) .trivial) (hm L τ hτ x hx))
    σ s s0 t t0 ⟨σ ∘ y, hy, fun i => (w696968.map hQ π σ y .trivial _ i).symm⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have h2 := v233583 (u := ht (Sum.elim s t)) hε h0 (hc π σ y .trivial hy).1
  choose y₀ hy₀ using hE
  obtain rfl : y = algebraMap E w687479 ∘ y₀ := funext fun v => (hy₀ v).symm
  obtain ⟨fs, w410163⟩ := (hP.sum E X _ s fun i => ⟨_, (w696968.map hS π _ y₀ .trivial _ i).symm⟩).1 s0
  obtain ⟨w785716, w368920⟩ := (hP.sum E X _ t fun i => ⟨_, (w696968.map hT π _ y₀ .trivial _ i).symm⟩).1 t0
  obtain ⟨-, add, smul, -⟩ := w105017 E X
  obtain ⟨f1, e1⟩ := smul (fun v => Real.log (⨆ i, v (t i))) (-1) w785716
  obtain ⟨f2, e2, -⟩ := add (fun v => Real.log (⨆ i, v (s i))) _ fs f1
  obtain ⟨w207706, w694113⟩ := smul _ (n π + 1 : ℝ)⁻¹ f2
  have e : (fun v => f π ⟨w687479, algebraMap E w687479 ∘ y₀, v⟩) = fun v => (n π + 1 : ℝ)⁻¹ *
      (Real.log (⨆ i, v (s i)) + -1 * Real.log (⨆ i, v (t i))) := funext fun v => by
    rw [eq_inv_mul_iff_mul_eq₀ hn.ne', w160708 _ v .trivial, neg_one_mul, ← sub_eq_add_neg]
  rw [e]
  refine ⟨w207706, ?_⟩
  rw [w694113, e2, e1, w410163, w368920, le_inv_mul_iff₀ hn]
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  generalize ht ((algebraMap E w687479 ∘ y₀) ∘ a π) = h at *
  have h3 : v319926 t - v319926 s ≤ ε π * h + (c π + |C π|) := by linarith [le_abs_self (C π)]
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have h5 : 0 ≤ n π * (finrank ℚ E * (ε π * h + (c π + |C π|))) := by positivity
  linarith

end w439130.w618655
