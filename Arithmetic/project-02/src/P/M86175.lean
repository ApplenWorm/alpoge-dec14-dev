import P.M47023
import P.M76839
import P.M22210
import P.M34101
import P.M03171
import P.M65371

noncomputable section
namespace w439130.w285463
open w705092 w705092.Field w705092.w113691 w541206 w541206.v476208 Module NumberField IsDedekindDomain
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F]

theorem w701820 (S : Finset (FinitePlace F)) : w563039 (S : Set (FinitePlace F)) =
    ∑ l ∈ S.map FinitePlace.equivHeightOneSpectrum.toEmbedding, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [w563039, finsum_mem_coe_finset, Finset.sum_map]
  rfl

theorem w798481.w765298 (T : w798481) (C : w285463 F) (S : Finset (FinitePlace F)) :
    C.w392824 (S.map FinitePlace.equivHeightOneSpectrum.toEmbedding) ↔
      ∀ w ∉ S, w130293 C.field C.w236986 w.1 := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (T.w926028 F C w _ fun a => by simpa using T.w109672 F w.maximalIdeal a).symm

theorem w798481.v037707 (T : w798481) (back : w084354.w998960) {g : ℕ} (pos : 0 < g) {A : Subalgebra F F⸨X⸩}
    (h : w742906 g A) : ∃ (C : w285463 F) (x : C.v294081) (j : C.field →ₐ[F] F⸨X⸩), C.w236986 = g ∧
      w877088 x j ∧ w801563 j = A ∧ ∀ w : FinitePlace F, w060234 g A w.1 → w130293 C.field g w.1 := by
  obtain ⟨K, _, _, j, gen, ⟨t, ht⟩, rfl, red⟩ := back F g A pos h
  obtain ⟨C, ⟨e⟩⟩ := T.w101694 F K (((T.w694513 F K).1 g).1 gen).1
  obtain ⟨up, w716100, off⟩ := T.transport F _ K e g
  obtain ⟨x, hx⟩ := (T.w372552 F C).2.1 (j.comp (e : _ →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
  refine ⟨C, x, _, ?_, hx, off j, fun w hw => w716100 _ (red w hw)⟩
  exact (((T.w694513 F _).1 _).1 (T.w395860 F C).2.2.1).2.symm.trans (((T.w694513 F _).1 g).1 (up gen)).2

theorem w459482 (T : w798481) (back : w084354.w998960) {g r : ℕ} {a b B : ℝ} (pos : 0 < g)
    (h : w685212 g r a b B) : w308967 g r a b B := by
  intro F E _ _ _ _ _ hr A S w482450 good m hm
  obtain ⟨C, x, j, rfl, hx, rfl, red⟩ := T.v037707 back pos w482450
  exact w701820 S ▸ h F E C x j _ hr rfl hx ((T.w765298 C S).2 fun w hw => red w (good w hw)) m hm

theorem w872799 (T : w798481) (w776098 : w052580) {g r : ℕ} {a b B : ℝ} (pos : 0 < g) (h0 : 0 ≤ a)
    (h : w308967 g r a b B) : w685212 g r a b (B + a * (r * small g)) := by
  classical
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm η θ h₁ h₂ h₃
  obtain ⟨S, rfl⟩ := FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S
  obtain ⟨w482450, reduce⟩ := w776098 F _ _ j pos (T.w395860 F C).2.2.1 hx.1
  have hpos : 0 < small C.w236986 := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small C.w236986) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  refine (h F E hr _ (S ∪ hT.toFinset) w482450 (fun w hw => ?_) m hm η θ h₁ h₂ h₃).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) ((T.w765298 C S).1 good w hw.1)
  have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    S.finite_toSet hT
  have hi : 0 ≤ w563039 (S ∩ {w : FinitePlace F | w (small C.w236986) ≠ 1}) :=
    finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hb := w564828.w799464.w206613 (small C.w236986) hpos hT
  have hl : (finrank ℚ F : ℝ) * Real.log (small C.w236986) ≤ r * small C.w236986 :=
    mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  rw [Equiv.finsetCongr_apply, ← w701820, Finset.coe_union, Set.Finite.coe_toFinset]
  unfold w563039 at hi hb ⊢
  nlinarith

theorem w388078 (T : w798481) (back : w084354.w998960) (h : w809471 ∧ w999670) : w564828 :=
  ⟨fun n pos a ha b B hB => h.1 n pos a ha b B
      (w459482 T back (by have := Nat.gcd_le_left 4 pos; omega) hB),
    fun g r two hr b hb a B hB => h.2 g r two hr b hb a B (w459482 T back (by omega) hB)⟩

theorem w150724 (T : w798481) (back : w084354.w998960) (good : w207489) (h : w705092.w710469) : w710469 := by
  intro F _ _ g pos
  obtain ⟨A, -, -, w482450, -⟩ := h F g pos
  obtain ⟨C, x, j, rfl, -, -, red⟩ := T.v037707 back pos w482450
  exact ⟨C, _, rfl, ⟨x⟩, (T.w765298 C (good F _ A pos w482450).toFinset).2 fun w hw => red w (by simpa using hw)⟩

end w439130.w285463
