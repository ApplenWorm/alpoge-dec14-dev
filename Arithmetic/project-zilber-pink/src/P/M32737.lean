import P.M58825
import P.M68205
import P.M82823
import P.M63826
import P.M92859
import P.M71821
import P.M36237
import P.M67102
import P.M14735
import P.M44267
import P.M96093
import P.M37943
import P.M25201
import P.M66711
set_option autoImplicit false
noncomputable section
section
namespace w810138.w557246
open MvPolynomial w810138.w250134
theorem w890531 : w810138.w527224.w840830 := fun _ hR => ⟨2, le_trans (by norm_num) hR, fun k _ _ => w810138.w557246.w408519.P.w413376 k⟩
theorem w565557 (H : w645496) (w797494 : w478572) : w104907 := by
  intro R₀ hR
  refine ⟨18, le_trans (by norm_num) hR, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ w468464 hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := w797494 σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul w468464 w468464)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ w468464
  have hP : v005914 (w284578 p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (w418758.v078602 _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have w456038 := Finset.mem_range.1 hk
      have c : v005914 (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [w318914]
      exact (c.mul (v005914.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (w284578 p) = 0 := by rw [w267333, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (w284578 p)) = w301269 T u := by
    rw [w924984, w267333, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, w301269]
  have key : ∃ g, v005914 g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      w301269 T u ^ (2 * Λ.card) * w026565 δ Λ (aeval x q) = aeval x g := by
    have w833695 : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, v005914.mono hq (by simp; omega) (by simp; omega), by simp [w026565]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (v005914.v512875 H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← v791119 δ x (a := none) (b := some i₀) (y := w026565 δ Λ (aeval x q)) (by simp) h1 (fun i n1 w570428 => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => w570428 (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [w026565, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [w026565]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have w673434 : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w468464 6)
  have w747348 : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have w583709 : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (w357067.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (w357067.v910903 i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
end w810138.w557246
end

section
namespace w810138.w250134
open Polynomial
theorem w169454 (p1 : w047994) (w042049 : w645496) (sg : w046919) (refl : w929370) (ext : w745613) (h4 : w836303) (w911673 : w009958) (prim : w053640)
    (w739387 : w771909) (w066388 : w192061) (w436514 : w104907) : w383571 := by
  intro n R₀ hR hn₀
  obtain ⟨c₀, b₀, w436514⟩ := w436514 R₀ hR
  let w539497 : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (w539497 W + 1) * w539497 W * (2 * w539497 W) + w539497 W ^ c₀
  let f2 : ℕ → ℕ := fun W => w539497 W + (w539497 W + (f1 W + 1) * w539497 W)
  let w946490 : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let w207706 : ℕ → ℕ := fun W => w946490 W + ((w946490 W + f2 W) * w946490 W + w539497 W * w539497 W) + (w539497 W + 1) * w539497 W
  have w034423 : w299695.w086616 _ w539497 := (w299695.w086616.const _).mul (w299695.w086616.v011996.pow 3)
  have w747348 : w299695.w086616 _ f1 := (((w034423.add (w299695.w086616.const 1)).mul w034423).mul ((w299695.w086616.const 2).mul w034423)).add (w034423.pow c₀)
  have w583709 : w299695.w086616 _ f2 := w034423.add (w034423.add ((w747348.add (w299695.w086616.const 1)).mul w034423))
  have w469344 : w299695.w086616 _ w946490 := (w299695.w086616.v011996.pow _).mul w299695.w086616.v011996
  have w462446 : w299695.w086616 _ w207706 := (w469344.add (((w469344.add w583709).mul w469344).add (w034423.mul w034423))).add ((w034423.add (w299695.w086616.const 1)).mul w034423)
  obtain ⟨c, e₁, hc⟩ := w462446.ex
  refine ⟨c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hn₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 0) b₀)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_⟩
  clear e₁ w462446
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O w216463 B w854993 hN hκ hx w513829 hC hS hO hB w361913
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (v436134 T) L κ x
  rw [← w854993] at he hu
  set u := ∑ i, (e i : L) * x i with w219420
  have hi : IsIntegral (v436134 T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (v436134 T) w216463 := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : v957260 T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have w198964 : u ∈ w216463 := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have w740717 : ∀ i, T i ∈ w216463 := fun i => w216463.algebraMap_mem ⟨T i, w176578 T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = w539497 W := ⟨_, rfl⟩
  have w247127 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have w850106 : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have w392929 : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans w247127
  have w705478 : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have w538570 : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have w592866 : w357067 T u X₂ (2 ^ X) := (w357067.v078602 Finset.univ fun i _ => (((w357067.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((w488775.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((w488775.v284890 le_rfl).pow le_rfl).mul (w488775.w504903 X₂))).le (by omega))
  obtain ⟨sd, Δ, w024994, -, ⟨b, w582664, hb⟩, -⟩ := w739387 _ L T hT u X₂ _ (w538570 X) w592866
  rw [hN'] at sd w582664
  obtain ⟨a, Δ', rfl, w870431⟩ := (w042049 _ Δ 0 0 0).2.2 w024994
  obtain ⟨δ, hδ⟩ := w066388 _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using w386903 w216463
  have w010438 : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (v436134 T) w216463 L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (v957260 T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have w217705 : ∀ m, mon m ∈ w216463 := fun m => mul_mem (prod_mem fun i _ => pow_mem (w740717 i) _) (pow_mem w198964 _)
  have sp : ∀ k ≤ N, w357067 T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (w592866.pow k).mono (Nat.mul_le_mul_right _ hk) ((w488775.w504903 X).pow (by omega)).2
  have w942729 : ∀ m, w357067 T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (w357067.v227210 Finset.univ fun i _ => ((w357067.v910903 (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => w526082 δ ext refl h4 w911673 hT d0 d1 hN w513829 hC hS hO hB g hg
    (Δ' ^ (2 * (w156585 N t.1).card)) (mul_mem (w217705 m) (pow_mem w198964 t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (w156585 N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (w156585 N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (w538570 _) (w538570 _)) (w538570 (f1 W))
    (((w942729 m).mul (sp t.2 (t.2.2.le.trans w010438))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (w156585 N t.1).card ≤ X := (w971530 N t.1).trans (w850106 _ _ _ (by omega) (by omega) (by omega))
      have hq : w418758 ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have w456038 : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have w475049 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine w006661 (B := 1) (by positivity) ?_ r1 w705478 (w538570 X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul w456038 w475049 (by positivity) (by positivity)
      have s1 := w436514 _ L T hT δ 0 d0 d1 u X _ (w156585 N t.1) (by omega) (w592866.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, w087246, w105579⟩ := (w864356 (e := p.1) (m := p.2)).1 hp
          have := w850106 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((w582664.pow (2 * (w156585 N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((w488775.v224196 X).pow (m := X) (by have := w850106 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (w488775.w504903 _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l w417284 w688451 w203289 w392273 using main
  have hκ' := w042532 (w920400 hT.1)
  have w125023 : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have w351312 : Fintype.card μ ≤ w946490 W := by
    rw [w125023, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, w965372⟩ := v957874 sg (w920400 hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.v164908 (w642267 w513829)))
    (fun t => hκ'.v164908 (by rw [map_pow]; exact pow_ne_zero _ (w642267 w870431))) w688451 w392273
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (w417284 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (w203289 m t)).2 s).trans (((w488775.v284890 (Y := X) (by omega)).mul ((w488775.v284890 (Y := X) (by omega)).mul
        ((w488775.v224196 _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [w125023]; simpa using w361913)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have w193289 : Ψ ∈ w216463 := sum_mem fun m _ => mul_mem (intCast_mem _ _) (w217705 m)
  have w635076 : w301269 T u ∈ w216463 := by
    rw [w301269, v765269]; exact sum_mem fun i _ => mul_mem (w216463.algebraMap_mem _) (pow_mem w198964 i)
  have w321399 : Ψ ≠ 0 := fun e => z0 (w329364 hT.1 u D₀ z e)
  have w631462 := w357067.v078602 Finset.univ fun m _ => ((w357067.v456241 (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast w965372 m)).mul (w942729 m)
  refine ⟨⟨Ψ * w301269 T u, mul_mem w193289 w635076⟩, fun e => mul_ne_zero w321399 (w472616 u) (congrArg Subtype.val e),
    (w631462.mul sd).mono (le_of_eq (by ring)) ((((w488775.v284890 w351312).mul ((((w488775.v284890 w351312).mul (w488775.w504903 _)).pow w351312).mul (w488775.w504903 _))).mul
      ((w488775.v224196 X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := w065117 hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.v341924 δ hT.1 d0 d1
  have w370381 : ∀ (g : L ≃ₐ[v436134 T] L), ∀ a ∈ w455416 T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.w455416 (w961592 (g : L →+* L) (w521144 g) ha))
  have w684590 := w008651 (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => w370381 _ _ w592866.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ w455416 T := mul_mem w631462.1 (pow_mem w592866.1 i)
      obtain ⟨b, hb⟩ := d.v343061 hB M ⟨_, mul_mem w193289 (pow_mem w198964 i)⟩ fun σ => hO.w455416 (w033388 σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.w018069 δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => w370381 _ _ m1) hb fun k hk => ?_
      have e1 : w026565 δ (w156585 N k) (Ψ * u ^ i) = ∑ m, (z m : L) * w026565 δ (w156585 N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, w648725 δ (δ.map_intCast _)]
      have e2 : w026565 δ (w156585 N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (w026565 δ (w156585 N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [w862795 δ _ (w778900 δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.v585129 k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w557157 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, w410163, hs⟩ := w032248 (K := v436134 T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at w410163
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), w410163, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans w684590
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (w370381 _ _ w592866.1)) ((O.valuation_le_one_iff _).1 (w370381 (g' * g ι) _ w592866.1))
end w810138.w250134
end

section
namespace w810138.w527224.w456837
open NumberField
theorem w976684 : w781503 := by
  intro R₀ hR
  refine ⟨7, le_trans (by norm_num) hR, fun Y w219439 w916073 w314287 hN => by_contra fun h => ?_⟩
  push Not at h
  have n0 : Y ^ 7 ≠ 0 := by positivity
  have c1 : w219439.primeFactors.card ≤ Y := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_
      ((Nat.le_of_dvd w314287 (Nat.prod_primeFactors_dvd w219439)).trans hN))
    exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have c2 : (Nat.primesLE (Y ^ 7)).card ≤ 2 * Y + 1 := by
    have sub : Nat.primesLE (Y ^ 7) ⊆ Finset.range (Y + 1) ∪ w219439.primeFactors := fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
      rcases le_or_gt p Y with c | c
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_union_right _ (b.mem_primeFactors (h p b c a) w314287.ne')
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have w915672 : Y ^ 7 + 1 ≤ 2 ^ (Y * 7) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have w905775 : Nat.lcmUpto (Y ^ 7) ≤ (2 ^ (Y * 7)) ^ (2 * Y + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (Finset.prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p n0).trans ((Nat.le_succ _).trans w915672)).trans
      (Nat.pow_le_pow_right (by positivity) c2)
  have w383179 := (Chebyshev.two_pow_le_mul_lcmUpto (Y ^ 7)).trans (Nat.mul_le_mul w915672 w905775)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at w383179
  have w550517 : 2 ^ 5 * Y ^ 2 ≤ Y ^ 7 := by
    rw [show Y ^ 7 = Y ^ 5 * Y ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w916073 5)
  nlinarith
end w810138.w527224.w456837
end

section
namespace w810138.w527224.I
open MvPolynomial
open w810138.w250134
theorem w552987 (p1 : w250134.w047994) (st : w250134.w907405) : w731722 := fun m R₀ hR _ => ⟨5, w299695.w718892 1 (le_trans (by norm_num) hR),
    fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX w512847 f hf e => by
  have a1 := w018520 h
  have v : ∀ φ : w377109 T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [v939105 φ (pow_mem (natCast_mem _ N) _) (w713358 _ a1 f), v855644 φ (natCast_mem _ N),
      w921950 φ a1]
    simp
  have w456038 := Nat.mul_le_mul_right Y hX
  have w475049 : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ w512847)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (w242273 h (mul_mem (pow_mem (natCast_mem _ N) _) (w713358 _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans w475049) w475049
    (by rw [v, funext h.w362701, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (w995734 h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩
theorem w983445 (r : w731722) : w714730 := fun g M m R₀ hR hg₀ _ hm₀ => by
  obtain ⟨c, b₁, H⟩ := r m R₀ hR hm₀
  refine ⟨(2 * g + 2) * c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 1 hg₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 1) b₁)
    refine w299695.up (w299695.v791119 (k := 1) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun σ _ L _ _ _ S X Z T ξ ev N I t h w838305 w512847 => ?_⟩
  obtain ⟨Y, w223984, y2, w501625⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ w512847⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, w418758 f D B → w418758 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) w501625 _ (((p.mono d le_rfl).v121055 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := w418758.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (w791833 T I.u)) w418758.v122109 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (w791833 T I.u')) w418758.v122109 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).v121055 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).v121055 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨w087246, w105579, w358612, h1, h2, h3, h4, q⟩
    refine ⟨w087246, w105579, w358612, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (w418758.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := w358612 c
      have := w358612 c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) w418758.v122109 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
end w810138.w527224.I
end

section
namespace w810138.w527224.w459039
open w810138.w250134 MvPolynomial Filter Topology
theorem w954005 (w042049 : w250134.w645496) (h3 : w250134.w478572) (w739387 : w250134.w771909) : w682842 := by
  intro n q R₀ hR _ hq₀
  refine ⟨q + 4, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hq₀)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have w541482 : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, w059768 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have w821985 : ∀ k, (N k * T 0 ^ e k : L) ∈ v436134 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (w176578 T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, w250134.v957260 T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold w250134.v957260
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := v436134 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (v436134 T) {b k}).algebraMap_mem ⟨_, w821985 k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd w855738 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ w024994 w619764 w434650 w726089 using fun k => (w739387 _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, w683407, w513829⟩ := (w042049 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => w024994 k)
  have w847787 : J ≠ 0 := fun h => w513829 (h ▸ dvd_zero _)
  have w228538 : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => w683407 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have w986238 : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, w196036 n (s k) ∣ w196036 n (X 0) ^ e k := fun k => by
    have : IsUnit (w196036 n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have w641148 : ∀ k i, i ≤ Y + 1 → w196036 n (s k) ^ i * w196036 n (Δ k) ∣ w196036 n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (w228538 k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := w986238 k
    omega
  have fs : ∀ k, w196036 n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (w400821 n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (w196036 n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let w721339 : MvPolynomial (Fin (n + 1)) ℤ →+* w377109 T := (w059768 T).codRestrict _ (w713358 _ (w113124 T))
  have ev : ∀ k (x : w377109 T), ((((p k).map w721339).eval x : w377109 T) : L) = Polynomial.aeval (x : L) (minpoly (v436134 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map w721339)).eval x : w377109 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (v436134 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← w855738,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ w721339 (w377109 T).subtype x, Polynomial.hom_eval₂ _ w721339 (w377109 T).subtype x⟩
  have w022064 : ∀ k, ((p k).map w721339).eval ⟨u k, (h k).2.1.w564880⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (w196036 n)).comp (Polynomial.C (w196036 n (s k)) * Polynomial.X),
    w196036 n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (w400821 n)).2 (mul_ne_zero (X_ne_zero _) w847787)),
    fun k => ?_, fun k => ?_⟩, w513829, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (w641148 k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := w726089 k (p k) (w855738 k)
    obtain ⟨c, hc⟩ := w641148 k 1 (by omega)
    have := congrArg (fun r => (r.map (w196036 n)).comp (Polynomial.C (w196036 n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (w196036 n (s k)) * (A.map (w196036 n)).comp (Polynomial.C (w196036 n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (w196036 n)).comp (Polynomial.C (w196036 n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have w747348 : ∀ k, w418758 (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : w250134.v957260 T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (w619764 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have w583709 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (w042049 _ J _ _ 0).2.1 a₀ (w683407 ▸ (w791833 Finset.univ w747348).mono w583709 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two w583709
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp w721339 = w059768 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [w576856, aeval_X, w273828 φ (w113124 T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (w022064 k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← w273828 φ (h k).2.1.w564880, ← hy, map_zero] at e2
    have w694113 : eval (w364621 fun i => val φ (T i)) (w196036 n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (w602764 _) _).trans (w541482 _ k)
    simp only [w468798.w634623, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, w602764, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, w694113]
    rwa [Polynomial.eval_map]
  · have w129223 : g (u k) ∈ w377109 T := w132351 (g : L →+* L) (w521144 g) (h k).2.1.w564880
    have w884060 : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, w521144]; ring
    have w586492 : g (u k) - u k ≠ 0 := by
      rw [w884060, ← w541482]; exact mul_ne_zero (sub_ne_zero.2 hg) ((w042532 hT.1).v164908 (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map w721339).binomExpansion ⟨u k, (h k).2.1.w564880⟩ (⟨_, w129223⟩ - ⟨u k, (h k).2.1.w564880⟩)
    rw [add_sub_cancel, w022064] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have w309973 : w250134.w301269 T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ w586492 (by unfold w250134.w301269; linear_combination -hc')
    obtain ⟨b', hb', w779527⟩ := w434650 k
    obtain ⟨r, hr⟩ := w228538 k
    have w033666 := congrArg (w059768 T) hr
    simp only [map_mul, map_pow, w576856, aeval_X] at w033666
    refine ⟨-(w059768 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (w713358 _ (w113124 T) _) c.2) hb'.w564880),
      a₀ + 1, ?_⟩
    rw [w309973, w884060] at w779527
    simp only [map_mul, map_pow, w541482]
    simp only [w576856, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * w779527 - (T 0 * aeval T J ^ a₀) * w033666
end w810138.w527224.w459039
end

section
namespace w810138.w527224.I
open Filter Topology Matrix MvPolynomial
open w810138.w468798 w810138.w250134
variable {g M : ℕ}
theorem w277025 (w079641 : v972529) (a2 : w810138.v011509) (w367541 : w468798.w153466) (w266215 : w468798.w490032) (c0 : w468798.v458626) (w032096 : w468798.w950737) (c2 : w468798.w817818) (w066881 : w468798.v773960) (p1 : w250134.w047994)
    (w541791 : w250134.w745613) (d1 : w864931) (d2 : w166321) (pr : w188776) (re : w731722) (w228561 : w682842) (op : w971083) : w017449 :=
    fun g M m n lv R₀ hR w706792 hm₀ hn₀ => by
  classical
  choose 𝓔 w465394 w926895 E2 using w706792.2.2
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨w229224, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := w228561 n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = R₀ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, w418758 (MvPolynomial.X (none : Option (w529675 g M)) ^ (8 * M ^ 2) - 1) Y (2 ^ Y) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, w418758 f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨w299695.w280880 _ (by omega), fun c₀ f hf =>
        w299695.w172116 (w465394 c₀ f hf) (by omega)⟩⟩
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * w229224), (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 1 hn₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 1 hm₀)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 1 w706792.1.le.1)
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 1 (le_refl R₀))
    have w810668 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 1) b₁)
    have w623347 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 1) b₂)
    refine w299695.up (w299695.v791119 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible exact w810668 _
      | with_reducible exact w623347 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D w512847 => ?_⟩
  have w838305 := D.two
  have w097175 : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * w229224) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := w018520 D.mod
  have w561542 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have w156992 : ∀ j, cond j τ' τ ∈ w499241 g ∧ w814753 M (cond j τ' τ) c₀ ≠ 0 ∧
      v455516 M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have w395471 := D.loc.2.2.2.2.1
  obtain ⟨w223984, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self w838305).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : w529675 g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (w838305.trans xl) xl
    (pow_mul X _ w229224 ▸ (w097175 (by omega)).trans w512847) _ (w100780 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, w087246, w105579, w358612, w862949, w343697, w330112⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le w838305 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      w242273 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have w972207 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have w622047 := fun Y (h : X ^ (c + 1) ≤ Y) => ((w418758.X 0).mul w105579).mono (w972207.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := v072991 w541791 op D.mod (Q := Q) (fun φ i => w343697 φ i _ (by
    simp [v939105 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) w561542 (sub_eq_zero.1 (by
      simpa using R I.u _ w223984 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, w395471, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, w368369, w740169⟩ := nz D.ty a1
  obtain ⟨U, u1, w780697, w991243⟩ := w066881 g M 𝒯 lv c₀ T₀ ((hT _).2 w368369)
  have n0 : ∀ p ∈ w703009 T ξ, eval p.1 (w965520 (v132272 J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, w473073, map_mul, aeval_X, e, v939105 φ (a1 _) (w713358 _ a1 G)] at h
    exact h2 _ ▸ w740169 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have w321856 := fun j => b.v738330 c0 w032096 w266215 U (Γ := w172155 g M) (u1 ▸ inf_le_left) (by
    rw [w780697, w991243]; exact fun _ h _ h' => w854133 w079641 a2 w367541 lv h h') w358612
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have w464246 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => w464246 _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => w464246 _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← w926895 c₀ _ (w156992 j).1 (w156992 j).2.1 f hf, (w156992 j).2.2, ← w395471]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [w921950 φ a1, ← funext h2, v767216, aeval_rename] at this
        rw [← this, ← w395471, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, w368369, n0 p hp.2 h j⟩
      rw [w780697, w991243]
      exact ⟨_, w795720 w367541 w368369.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [w780697, w991243] at w321856
  have p0 : (w364621 fun i => val ev (T i), S) ∈ w703009 T ξ := ⟨ev, rfl, fun i => (D.mod.w362701 i).symm⟩
  have p1' : eval (w364621 fun i => val ev (T i)) (w965520 (v132272 J)) ≠ 0 := fun h => w087246 (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (w622047 Z ((w097175 (by omega)).trans w512847)) ((w473073 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := v569708 w079641 a2 w367541 w266215 c0 c2 d1 d2 pr lv w087246 (size p1 (w100780 (w622047 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self w838305).le) (w097175 (Nat.le_add_right _ _))))
    ((p1 _ J _ _ w105579).1.trans (w097175 (by omega))) w358612 w862949 (w097175 (by rw [Fintype.card_fin]; omega)) w330112 b
    (fun p hp => ⟨hp.1.trans w395471, hp.2⟩) w321856 (v₀ := fun j => w074208 (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, w795720 w367541 w368369.1 (w156992 j).1 (w156992 j).2.1 (w156992 j).2.2 (n0 _ p0 p1' j)⟩
  have w271599 := ((d2 g).2.2.2 fun j => w074208 (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (w271599 false)).trans ((w367541 g).1 τ D.loc.1),
    (congrArg sym (w271599 true)).trans ((w367541 g).1 τ' D.loc.2.1), rfl⟩
end w810138.w527224.I
end

section
namespace w810138.w527224.R
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w074208 w624951 w052118 v996760 w925139 v017302 w468274 w177209 w990159)
open w810138.w250134 (IC w455416 w377109 v436134 val w059768 v827334 w357067 w418758)
variable {g M m n : ℕ}
theorem w540805 (m c : ℕ) (C : ℝ) : ∃ e : ℕ,
    e = (1 * m + 5 + 1 + 1 + 1) * c + (⌈C⌉₊ + (1 * m + 0 + 1 + 5 + 0 + 1)) ∧ ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, e₁, hk⟩ : ∃ k : ℕ, k = ⌈C⌉₊ ∧ C ≤ k := ⟨_, rfl, Nat.le_ceil C⟩
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), by rw [e₁], fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have w747348 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have w583709 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have w462446 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have w810668 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (w994896.w943659 (by positivity) w747348 m)
  have w623347 : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := w994896.w571527 hW w747348 (w994896.w019502 hW (by positivity) w462446 (w994896.w019502 hW h3 w747348 w583709))
  have w355749 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨w994896.w369498 hW (w994896.w943659 (by positivity) (w994896.w571527 hW (w994896.w571527 hW w810668 w623347) w462446) c) (Nat.le_add_right _ _),
    w994896.w369498 hW (w994896.w019502 hW (by positivity) (hk.trans (w994896.w962675 hW k))
      (w994896.w571527 hW (w994896.w019502 hW (by positivity) (w994896.w571527 hW w810668 w355749) w623347) w355749)) (Nat.le_add_left _ _)⟩
theorem w836893 (w079641 : v972529) (p1 : w250134.w047994) (h3 : w250134.w478572) (w969539 : w645496.w172155) (w120277 : w299695.w329725) : w721227 := by
  rintro g M m n - R₀ hR ⟨w113447, w596958, -⟩ hm₀ -
  have hM := w113447.v585129
  have hC := w120277 g M R₀ w113447
  obtain ⟨e, e₁, he⟩ := w540805 m R₀ (w299695.E 4 R₀)
  refine ⟨e, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 4 hm₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 4 (le_refl R₀))
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 4) (le_refl (w299695.E 4 R₀)))
    refine w299695.up (w299695.v791119 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ w463224 hX hY w775528 W hW p hp ⟨q, a, q0, w087246, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := w775528.w715738 p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, w892296]
  have w573381 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [w250134.v939105 φ (natCast_mem _ N) (w239502 w463224.pos (w463224.hs i).1), w250134.v009364, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, w560602⟩ := h3 _ L T w463224.basis _ (w463224.hs i).1
      have w531508 := w766869 φ (w463224.hs i).w564880 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, w573381] at w531508
      have := w994896.w680485 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (w560602 _ _ (one_le_pow₀ one_le_two) (w463224.hs i) k)).1) _ w531508
      exact ⟨this.1, this.2.trans (a2 ▸ w242273 w463224 i)⟩
  obtain ⟨k, w456038, w475049, w303567⟩ := w994896.w429451 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast w463224.pos.ne')
  have w824431 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (w303567 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have w660186 : w645496.w231743 M k (v379739 p.2) := ⟨hτ, w456038, hz ▸ w824431 _, fun c₁ c => by
    have := div_mem (w824431 (I.u c)) (w824431 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, v455516, v455516, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : w645496.v489348 M k (v379739 p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / w814753 M (v379739 p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← v455516, ← (hr c).1, mul_assoc]
    refine ⟨w303567 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have w743629 : ∀ x ∈ w377109 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [w250134.w273828 _ hx, w250134.w273828 _ hx]; rfl
    have w747348 := (w463224.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [w743629 _ (w250134.w113124 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [w743629 _ (w463224.hs _).w564880, w573381] at w747348
    have w583709 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (w747348.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, w570428⟩ := he X Y _ W hX hY hW (by simpa using w475049)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := w596958 _ k _ w660186 ho
  obtain ⟨γ, hγ⟩ := w113447.red.1 _ hτ
  obtain ⟨w674330, w399631⟩ := (w969539 g γ _).2 M _ _ k w113447.base hM w660186
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [w990159, show sym (w177209 γ (w701003 false p.2.1)) = _ from w809892 (w994896.w093076 w079641 γ hτ).1.1]
  exact ((hC _ k _ (w113447.red.2.1 _ hγ) w674330 (w399631 _ ho) i j).trans w570428).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])
end w810138.w527224.R
end

section
namespace w810138.w527224.R
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w074208 w624951 w052118 v996760 w925139 v017302 w468274 w177209 w990159)
open w810138.w250134 (IC w455416 w377109 v436134 val w059768 v827334 w357067 w418758)
variable {g M m n : ℕ}
theorem w947109 (g m : ℕ) : ∃ c : ℕ,
    c = (m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1) ∧ ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), rfl, fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := w994896.w943659 (by positivity) (w994896.w019502 hW (Nat.cast_nonneg l) (w994896.w962675 hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast w994896.w369498 hW (w994896.w571527 hW (w994896.w962675 hW (m + 1)) (w994896.w571527 hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast w994896.w369498 hW (w994896.w571527 hW (w994896.w962675 hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem w971300 (H : w777587) : w969687 := by
  intro g M m n w306891 hM R₀ hR hg₀ _ hm₀ _
  obtain ⟨c, e₁, hc⟩ := w947109 g m
  refine ⟨c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hg₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hm₀)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N l G w463224 hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ w306891
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := w671193 H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := w671193 H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := w642565 hM h4 hl (w557246.w457717 s1 N) fun b c hc => by rw [s2 b c hc]; exact w463224.hs _
  obtain ⟨-, p'⟩ := w642565 hM h4 hl (w557246.w457717 t1 N) fun b c hc => by rw [t2 b c hc]; exact w463224.hs _
  obtain ⟨n1, w570428⟩ := hc X l hX
  have w074350 : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two w570428
  let x : (Fin m ⊕ Unit) ⊕ ((w613553 g → Fin (4 * l)) ⊕ (w613553 g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (v436134 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (v436134 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a w463224.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨w747348, w583709⟩ := w686649 hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, w462446⟩ := w686649 hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ w463224.pos (hx (.inl (.inl i))), w747348 k, w583709 a, w462446 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (w463224.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) w074350
    · exact (p' _).mono (by omega) w074350
end w810138.w527224.R
end

section
namespace w810138.w292825
open Matrix Complex w810138.w047994
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open w810138.w527224
open w810138.w250134 (v436134)
theorem w580536 (w606828 : w334258) (aut : F.w781405) (t0 : w988198) : w455825 := by
  intro g M m n lv R₀ hR w706792 _ _
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (w613553 g × w613553 g)) + (8 * M ^ 2 + 7 * Fintype.card (w613553 g × w613553 g)))), (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w706792.1.w131021)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w706792.1.le.1)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G w097175 w468464 w702372 ⟨⟨s1, s2, n1, w570428, w337609, w012213⟩, w022064, w419095⟩
  have w066048 : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨w066048.ne'⟩
  have pr := w922891 w066048
  have al : Algebra.IsAlgebraic (v436134 T) L := w097175.basis.isAlgebraic_field
  have w067778 : Countable (v436134 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have w809109 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (v436134 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [w022064, w022064, w574779, w574779, zpow_natCast, e])⟩)
  have f2 : ∀ (U : v574918 g → L) τ, (∀ a, G.j (U a) = v482476 l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    w557246.w398329 U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact w582909 t0 w702372 _ _ fun i => ⟨b i, by simp⟩)
  have w207706 := ((f1.union (f2 _ _ fun a => (w419095 a).1)).union (f2 _ _ fun a => (w419095 a).2)).to_subtype
  let E := IntermediateField.adjoin (v436134 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (v436134 T) := by
    rw [IntermediateField.adjoin_adjoin_left, v893965.K, ← Set.union_assoc, ← Set.union_assoc]
  have w544493 : FiniteDimensional (v436134 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have w635076 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := v894845 (D := Fin (32 * l ^ 2) × w063846 g M l × w063846 g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = w731930 c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = w731930 c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := w625226 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := w494647 w606828 t0 lv w702372 s1 n1 (σ := s) (w337609 ▸ fx _) fun c => (w012213 c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := w494647 w606828 t0 lv w702372 s2 w570428 (σ := s) (w337609 ▸ fx _) fun c => (w012213 c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, w022064, w574779, map_zpow₀, e],
        fun a h => by rw [hs, (w419095 a).1, hd], fun a h => by rw [hs, (w419095 a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (v436134 T) E K, (Module.finrank_mul_finrank (v436134 T) E K).ge.trans ?_⟩
  have w747348 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have w583709 : Fintype.card (w063846 g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (w613553 g × w613553 g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left w747348 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (w097175.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul w747348 (Nat.mul_le_mul w583709 w583709)))
end w810138.w292825
end
