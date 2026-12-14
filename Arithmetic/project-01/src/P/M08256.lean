import P.M45289
import P.M99478

set_option autoImplicit false
namespace w675311.E
open MvPolynomial NumberField IsDedekindDomain w341306

theorem w688725 : v119115 → w990209 → w565188 := by
  classical
  intro w570199 w802353
  have w091031 := w570199.tow566127
  have w281353 := w570199.w927024
  have sh := w570199.w988942
  have ge := w570199.w149801
  have w338389 := w570199.w043282
  have w302158 := w570199.w356663
  have sz := w570199.w949426
  obtain ⟨c, cc, w733344⟩ := w802353.w817062
  refine ⟨fun σ₀ => c σ₀ + c σ₀ + 1, Computable.succ.comp ((w802353.w382273 c c).2 cc cc).1,
    fun σ₀ s N n d a b K _ _ F₀ w645331 a0 hF₀ S hM w779923 => ?_⟩
  have g1 := w733344 σ₀ N (by omega) K
  have g2 := w733344 σ₀ 1 (by omega) K
  obtain ⟨c₃, h3⟩ := w570199.w050328 s N n d a b (Module.finrank ℚ K)
  obtain ⟨c₄, h4⟩ := sz.2 s N d
  obtain ⟨-, D1, -⟩ := w881619.w225675 S
  obtain ⟨w674330, w399631⟩ := w281353.2 K
  have comb : ∀ (F : w572068 s N K) (u α : Kˣ) (g γ : GL (Fin N) K), C (α : K) * w547636 γ.val F =
      C ((α * u⁻¹ : Kˣ) : K) * w547636 (g⁻¹ * γ).val (C (u : K) * w547636 g.val F) := fun F u α g γ => by
    rw [(w091031.w547636 s N K _).2.2.1, (w091031.w547636 s N K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul,
      ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨u₀, D, w109557, hD⟩ : ∃ (u : Kˣ) (D : ℕ), 0 < D ∧ ∀ O : ValuationSubring K, O.valuation (D : K) = 1 →
      w805518 n d a b O (C (u : K) * F₀) := by
    obtain ⟨H, hH⟩ := (insert 0 (F₀.support.image F₀.coeff)).finite_toSet.image
      (fun x => Real.exp (Height.logHeight₁ x)) |>.bddAbove
    obtain ⟨t, t0, -, ht⟩ := (h4 K F₀ (max 1 H) hF₀.w248965 (le_max_left _ _)).2 hF₀.pos fun α => by
      have h1 : Real.exp (Height.logHeight₁ (F₀.coeff α)) ≤ max 1 H := le_max_of_le_right (hH ⟨_, Finset.mem_coe.2
        (Finset.mem_insert.2 (or_iff_not_imp_left.2 fun h => Finset.mem_image_of_mem _ (mem_support_iff.2 h))), rfl⟩)
      obtain ⟨⟨e, e0, e1, e2⟩, w694113⟩ := (sh K (F₀.coeff α)).1
      exact ⟨⟨e, e0, e1.trans h1, e2⟩, fun ι => (w694113 ι).trans h1⟩
    let u := Units.mk0 ((t : K) ^ ((s + 1) * d)) (pow_ne_zero _ (Nat.cast_ne_zero.2 t0.ne'))
    obtain ⟨D, w109557, -, hD⟩ := h3 K (C (u : K) * F₀) (max 1 _) le_rfl (le_max_left _ _) (((ge s N n d a b K F₀).1 hF₀).2.1 u).1
      fun α => ⟨(ht α).1, fun ι => le_max_of_le_right ((ht α).2 ι)⟩
    exact ⟨u, D, w109557, hD⟩
  obtain ⟨hF, e0⟩ := ((ge s N n d a b K F₀).1 hF₀).2.1 u₀
  rw [← e0] at hM w779923
  have e1 : ∀ (α : Kˣ) (γ : GL (Fin N) K), C ((α * u₀ : Kˣ) : K) * w547636 γ.val F₀ = C (α : K) * w547636 γ.val (C (u₀ : K) * F₀) :=
    fun α γ => by rw [(w091031.w547636 s N K _).2.2.1, Units.val_mul, C_mul, mul_assoc]
  generalize C (u₀ : K) * F₀ = F at hD hF hM w779923 e1
  have w350296 : C ((1 : Kˣ) : K) * w547636 (1 : GL (Fin N) K).val F = F := by
    rw [Units.val_one, Units.val_one, C_1, one_mul, (w091031.w547636 s N K F).1]
  have w656176 := fun g => (((ge s N n d a b K F).1 hF).1 g).1
  have w281695 := fun u g => (((ge s N n d a b K _).1 (w656176 g)).2.1 u).1
  obtain ⟨S₀, h₀⟩ := w881619.v187697 ({(D : K)⁻¹} : Finset K)
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (u : Kˣ) (g : GL (Fin N) K), (v ∉ S₀ → u = 1 ∧ g = 1) ∧
      (v ∉ S → w279385 n d a b (v.valuation K).valuationSubring (C (u : K) * w547636 g.val F)) := fun v => by
    by_cases m' : v ∈ S
    · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
    obtain ⟨g, h⟩ := w779923 v m'
    obtain ⟨u, hu⟩ := ((w338389 s N n d a b K (v.valuation K).valuationSubring _ (w656176 g).w248965).1 (w656176 g).ne).1
    rw [← (w338389 s N n d a b K ⊤ F hF.w248965).2.1 u g] at h
    by_cases m : v ∈ S₀
    · exact ⟨u, g, fun h => (h m).elim, fun _ => ⟨hu, h⟩⟩
    refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
    have := sz.1 K (v.valuation K).valuationSubring
    have w := hD _ (w881619.v791575 _ (Nat.cast_ne_zero.2 w109557.ne') (natCast_mem _ D) (h₀ v m _ (Finset.mem_singleton_self _)))
    rw [← w350296] at w
    rw [comb F u 1 g 1] at w ⊢
    exact (w302158 s N n d a b K _ _ _ _ a0 hF.pos (w281695 u g).w248965 ⟨hu, h⟩ w).1
  choose u g w802905 w538570 using ch
  obtain ⟨σ, hσ⟩ := w881619.w443571 K
  obtain ⟨γ, t, t0, w344057, ht⟩ := g1 S₀ g fun v m => (w802905 v m).2
  obtain ⟨γ', t', w579078, tl', ht'⟩ := g2 S₀ (fun v => σ (u v)) fun v m => (congrArg σ (w802905 v m).1).trans (map_one σ)
  obtain ⟨α, hα⟩ := hσ γ'
  refine ⟨α * u₀, γ, t * t', Nat.mul_pos t0 w579078, ?_, fun O o => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul w344057 tl' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans w344057)).trans
      (w802353.w848280 _ _ _ 0 0 _ 0 Module.finrank_pos D1).2.2.2.1
  rw [e1]
  obtain rfl | ⟨v, rfl⟩ := w674330 O
  · exact ((w338389 s N n d a b K ⊤ F hF.w248965).2.2 (((w338389 s N n d a b K ⊤ F hF.w248965).1 hF.ne).2 hM)).2.1 _ γ
      (w881619.v791575 _ α.ne_zero (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
      fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
  obtain ⟨p, w042049⟩ := w881619.v236714 _ o
  obtain ⟨p1, p2⟩ := w881619.v236714 _ p
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  have w := ht' v 0 0
  simp only [(hα (u v)).1, (hα (u v)).2] at w
  rw [comb F (u v) α (g v) γ]
  refine ((w338389 s N n d a b K _ _ (w281695 (u v) (g v)).w248965).2.2 (w538570 v fun m => w399631 S v m w042049)).2.1 _ _
    (w881619.v791575 _ (Units.ne_zero _) (mm _ w.1) (w881619.w215329 _ p2 (mm _ w.2))) fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact w881619.w215329 _ p1 (mm _ (ht v i j).2)

end w675311.E
