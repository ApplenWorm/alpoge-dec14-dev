module
public import P.M48503
public import P.M83490
public import P.M56140
public import P.M16151

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField MvPolynomial w439130.V.w618655

namespace w275913

section Bounds
variable {G G' : ℕ → ℕ}

theorem w331226 (hG : w767388 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem w496146 (hG : w767388 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (w331226 hG _).le

theorem w877084 (hG : w767388 G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := w331226 hG (G^[n] b)
    omega

theorem w089393 (hG : w767388 G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem v435866 (hG : w767388 G) (b : ℕ) : b.factorial ≤ G b :=
  calc b.factorial ≤ b ^ b := Nat.factorial_le_pow b
    _ ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem w967015 (w513829 : v383889 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    w496146 w513829.1 g (by have := w877084 w513829.1 g 99; omega)
  have h3 : w126701 G g ≤ G' g := by simpa using w513829.2 g
  exact h2.trans h3

def w657352 (G : ℕ → ℕ) (g : ℕ) : ℕ := (2 ^ G^[5] g).factorial

theorem w830159 (w513829 : v383889 1 G G') (g : ℕ) : w657352 G g ≤ G' g := by
  have hG := w513829.1
  calc w657352 G g ≤ G (2 ^ G^[5] g) := v435866 hG _
    _ ≤ G (G (G^[5] g)) := hG.1 (w089393 hG _)
    _ = G^[7] g := by simp only [Function.iterate_succ_apply']
    _ ≤ G' g := w967015 w513829 g (by norm_num)

end Bounds

section w535222
variable {α K L : Type} [Field K] [Field L]

lemma w517756 (S : Finset α) (q : MvPolynomial (α ⊕ α) ℤ) :
    ∃ (n : ℕ) (q' : MvPolynomial α ℤ), ∀ (M : Type) [Field M] (v : α → M),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun M _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun M _ v w573381 => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' M v w573381, ← hq' M v w573381]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun M _ v w573381 => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' M v w573381]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun M _ v w573381 => ?_⟩
        have h0 : v i ≠ 0 := (w573381 i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' M v w573381, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun M _ v w573381 => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((w573381 i).2 h)
        simp [h0]

def w545595 (v : α → L) : α ⊕ α → L := Sum.elim v fun a => (v a)⁻¹

lemma w909975 [Finite α] {ξ : α → K} {x : α → L} (h : w440010 ξ x)
    (hx : ∀ i, ξ i ≠ 0 ↔ x i ≠ 0) : w440010 (w545595 ξ) (w545595 x) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := w517756 (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx i
  rw [w545595] at hq
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  rw [w545595]
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hx i).1 hi

end w535222

variable {r N : ℕ}

abbrev v209447 (r N : ℕ) := Option (Fin N) × Fin (r + 1)

abbrev w274393 (r N : ℕ) := Option (Fin (r + 1) ⊕ (Fin N × Fin (r + 1)))

def v455516 (a b : v209447 r N) : MvPolynomial (v209447 r N ⊕ v209447 r N) ℤ := X (.inl a) * X (.inr b)

@[simp] lemma w016105 {M : Type} [Field M] (v : v209447 r N → M) (a b : v209447 r N) :
    aeval (w545595 v) (v455516 a b) = v a * (v b)⁻¹ := by
  simp [v455516, w545595]

def w167067 {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : v209447 r N → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def v371670 (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1))
    (i : Fin N × Fin (r + 1)) : w274393 r N → MvPolynomial (v209447 r N ⊕ v209447 r N) ℤ
  | none => v455516 (some i.1, i.2) (some i.1, ch i)
  | some (.inl l) => v455516 (none, l) (none, o)
  | some (.inr k) =>
    if k ∈ S then v455516 (some k.1, k.2) (some k.1, ch k) * v455516 (some i.1, ch i) (some i.1, i.2) else 1

theorem v063517 {K : Type} [Field K] [CharZero K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : v209447 r N → K)
    (H : ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → w737083 Λ O (fun l => ξ (none, l)) →
      ∃ j, w737083 Λ O fun l => ξ (some j, l))
    {o : Fin (r + 1)} {ch : Fin N × Fin (r + 1) → Fin (r + 1)} {i : Fin N × Fin (r + 1)} (ho : Λ o = ∅)
    (w938824 : ξ (none, o) ≠ 0) (hi : i ∈ w167067 Λ ξ) (hch : ∀ k ∈ w167067 Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    (aeval (w545595 ξ) (v371670 (w167067 Λ ξ) o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (w545595 ξ) (v371670 (w167067 Λ ξ) o ch i b)) := by
  classical
  set S := w167067 Λ ξ
  set z : w274393 r N → K := fun b => aeval (w545595 ξ) (v371670 S o ch i b)
  set A := Algebra.adjoin ℚ (Set.range z)
  have w338755 : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  have hu : z none = ξ (some i.1, i.2) * (ξ (some i.1, ch i))⁻¹ := by simp [z, v371670]
  have w802658 : ξ (some i.1, i.2) ≠ 0 := hi.2
  have hc0 : ξ (some i.1, ch i) ≠ 0 := hch i hi
  have hu0 : z none ≠ 0 := by rw [hu]; exact mul_ne_zero w802658 (inv_ne_zero hc0)
  by_contra hnot
  let f : A.toSubring := ⟨z none, w338755 none⟩
  have hI : Ideal.span {f} ≠ ⊤ := by
    intro htop
    obtain ⟨v, w573381⟩ := (Ideal.span_singleton_eq_top.mp htop).exists_right_inv
    apply hnot
    have h1 : z none * (v : K) = 1 := congrArg Subtype.val w573381
    rw [inv_eq_of_mul_eq_one_right h1]
    exact v.2
  obtain ⟨V, w030833, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hQ : ∀ c : ℚ, (c : K) ∈ V := fun c => by
    have := w030833 (Subalgebra.algebraMap_mem A c)
    simpa using this
  have hint : w737083 Λ V (fun l => ξ (none, l)) := by
    refine ⟨o, ho, w938824, fun l => ?_⟩
    have := w030833 (w338755 (some (.inl l)))
    simpa [z, v371670, div_eq_mul_inv] using this
  obtain ⟨j, o', ho', w713276, w264725⟩ := H V hQ hint
  have hk : (j, o') ∈ S := ⟨ho', w713276⟩
  have w960916 : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
  have h1 : z (some (.inr (j, o'))) ∈ V := w030833 (w338755 _)
  have h2 : ξ (some j, ch (j, o')) / ξ (some j, o') ∈ V := w264725 _
  have h3 : (z none)⁻¹ ∈ V := by
    have e : (z none)⁻¹ = z (some (.inr (j, o'))) * (ξ (some j, ch (j, o')) / ξ (some j, o')) := by
      rw [hu]
      simp only [z, v371670, if_pos hk, map_mul, w016105]
      field_simp
    rw [e]
    exact mul_mem h1 h2
  have hlt : V.valuation (z none) < 1 := (V.mem_nonunits_iff).1 (hV ⟨f, Ideal.subset_span rfl, rfl⟩)
  have hle := (V.valuation_le_one_iff _).mpr h3
  have h5 := congrArg V.valuation (mul_inv_cancel₀ hu0)
  rw [map_mul, map_one] at h5
  exact lt_irrefl _ (h5 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)

theorem w453811 {G : ℕ → ℕ} (w947525 : v074912.v602443 G) {E : w198150} {g : ℕ} (hτ : Fintype.card E.τ ≤ g)
    (hy : ∀ l, w854558 g E.y (E.y l)) {q : E.K} (hq : q ∈ (⊥ : IntermediateField ℚ E.K))
    (hs : w854558 g E.y q) : ∃ n : ℤ, (((2 ^ G g).factorial : ℕ) : E.K) * q = n := by
  classical
  obtain ⟨a, b, -, hb, w055743, hab⟩ := w947525.2.2.2.2.1 E g E.τ E.y q ⟨hτ, hτ, hy⟩ hs ((bot_le : (⊥ : IntermediateField ℚ E.K) ≤ gen E.y) hq)
  obtain ⟨q₀, rfl⟩ := IntermediateField.mem_bot.mp hq
  have w724196 : C q₀ * map (algebraMap ℤ ℚ) b - map (algebraMap ℤ ℚ) a = 0 := by
    apply E.indep
    simp only [map_sub, map_mul, aeval_C, aeval_map_algebraMap, map_zero]
    rw [mul_comm, hab, sub_self]
  have hb' : b ≠ 0 := fun h => w055743 (by simp [h])
  obtain ⟨β, hβ⟩ := (MvPolynomial.ne_zero_iff).mp hb'
  have hcoeff : (b.coeff β : ℚ) * q₀ = a.coeff β := by
    have := MvPolynomial.eq_zero_iff.mp w724196 β
    simp only [coeff_sub, coeff_C_mul, coeff_map, algebraMap_int_eq, eq_intCast] at this
    linear_combination this
  have hle : (b.coeff β).natAbs ≤ 2 ^ G g :=
    (Finset.single_le_sum (f := fun a => (b.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_support_iff.mpr hβ)).trans hb.2
  have hdvd : (b.coeff β).natAbs ∣ (2 ^ G g).factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hβ) hle
  obtain ⟨e, he⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨e * a.coeff β, ?_⟩
  have w681963 : (((2 ^ G g).factorial : ℕ) : E.K) = ((b.coeff β * e : ℤ) : E.K) := by exact_mod_cast he
  rw [w681963]
  have hc : ((b.coeff β : ℤ) : E.K) * ((q₀ : ℚ) : E.K) = ((a.coeff β : ℤ) : E.K) := by
    have := congrArg (algebraMap ℚ E.K) hcoeff
    simpa using this
  simp only [Int.cast_mul, eq_ratCast] at hc ⊢
  calc (b.coeff β : E.K) * e * q₀ = e * ((b.coeff β : E.K) * q₀) := by ring
    _ = e * a.coeff β := by rw [hc]

theorem w799222 {ι K : Type} [Field K] [CharZero K] {L : IntermediateField ℚ K} (p : MvPolynomial ι L)
    (D : ℕ) (hp : ∀ a, ∃ n : ℤ, (D : K) * (p.coeff a : K) = n) :
    ∃ p' : MvPolynomial ι ℤ, ∀ z : ι → K, aeval z p' = D * aeval z p := by
  classical
  choose n hn using hp
  refine ⟨∑ a ∈ p.support, monomial a (n a), fun z => ?_⟩
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum, algebraMap_int_eq, eq_intCast, ← hn]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [IntermediateField.algebraMap_apply]
  ring

variable {G : ℕ → ℕ}

theorem w487460 (hA : v074912.w353828 G) (hG : w767388 G) {E : w198150} {g : ℕ} {ξ : v209447 r N → E.K}
    (hF : ∀ v, w854558 g E.y (ξ v)) (a b : v209447 r N) : w854558 (G (G g)) E.y (ξ a * (ξ b)⁻¹) :=
  (hA E (G g) _ _ ((hF a).mono (w331226 hG g).le) (v074912.w353828.v308409 hA (hF b))).2.1

theorem w364065 (hA : v074912.w353828 G) (hG : w767388 G) {E : w198150} {g : ℕ} {ξ : v209447 r N → E.K}
    (hF : ∀ v, w854558 g E.y (ξ v)) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1)) (b : w274393 r N) :
    w854558 (G (G (G g))) E.y (aeval (w545595 ξ) (v371670 S o ch i b)) := by
  classical
  rcases b with _ | (l | k)
  · simpa [v371670] using (w487460 hA hG hF _ _).mono (w331226 hG _).le
  · simpa [v371670] using (w487460 hA hG hF _ _).mono (w331226 hG _).le
  · by_cases hk : k ∈ S
    · simpa [v371670, hk] using (hA E _ _ _ (w487460 hA hG hF (some k.1, k.2) (some k.1, ch k))
        (w487460 hA hG hF (some i.1, ch i) (some i.1, i.2))).2.1
    · have h1 := v074912.w353828.v456241 hA (hF (none, 0)) 1 (by simp [Nat.one_le_two_pow])
      have h2 : w854558 (G (G (G g))) E.y ((1 : ℤ) : E.K) :=
        h1.mono ((w331226 hG _).le.trans (w331226 hG _).le)
      simpa [v371670, hk] using h2

theorem w131308 (w947525 : v074912.v602443 G) (hG : w767388 G) {E : w198150} {g : ℕ}
    {ξ : v209447 r N → E.K} (hF : E.w889322 g ξ) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1))
    (hu0 : aeval (w545595 ξ) (v371670 S o ch i none) ≠ 0)
    (hmem : (aeval (w545595 ξ) (v371670 S o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (w545595 ξ) (v371670 S o ch i b))) :
    ∃ P : MvPolynomial (w274393 r N) ℤ, (w657352 G g : E.K) =
      aeval (w545595 ξ) (v371670 S o ch i none) *
        aeval (fun b => aeval (w545595 ξ) (v371670 S o ch i b)) P := by
  classical
  set z : w274393 r N → E.K := fun b => aeval (w545595 ξ) (v371670 S o ch i b)
  set u := z none
  have hA := w947525.w496484
  set g₁ := G (G (G g))
  have hgg : g < G g := w331226 hG g
  have hg₁ : G g ≤ g₁ := (w331226 hG _).le.trans (w331226 hG _).le
  have hsize : ∀ b, w854558 g₁ E.y (z b) := w364065 hA hG hF.2.2 S o ch i
  have hρ : w854558 g₁ E.y u⁻¹ := by
    have := (w487460 hA hG hF.2.2 (some i.1, ch i) (some i.1, i.2)).mono (w331226 hG (G (G g))).le
    convert this using 1
    simp [u, z, v371670]
  let c : Empty → E.K := fun e => e.elim
  have hc : E.w889322 g₁ c := ⟨hF.1.trans (hgg.le.trans hg₁), by simp, fun e => e.elim⟩
  have hcard : Fintype.card (w274393 r N) ≤ g₁ := by
    have h1 : Fintype.card (w274393 r N) = Fintype.card (v209447 r N) + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have := hF.2.1
    omega
  have w191572 : E.w889322 g₁ z := ⟨hF.1.trans (hgg.le.trans hg₁), hcard, hsize⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) u⁻¹ := by
    have hle : Algebra.adjoin ℚ (Set.range z) ≤
        (Algebra.adjoin (gen c) (Set.range z)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    have h2 := isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range z)) (A := E.K)
      (x := ⟨u⁻¹, hle hmem⟩)
    exact h2
  obtain ⟨W, w295639, -, w292249, hW⟩ := w947525.v950772 E g₁ Empty (w274393 r N) c z u⁻¹ hc w191572 hρ hint
  have hbot : gen c = ⊥ := by rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
  have hy : ∀ l, w854558 (G g₁) E.y (E.y l) := fun l =>
    ((hA E g (ξ (none, 0)) (ξ (none, 0)) (hF.2.2 _) (hF.2.2 _)).2.2.2.2.1 l).mono (hG.1 (hgg.le.trans hg₁))
  have hτ : Fintype.card E.τ ≤ G g₁ := hF.1.trans (hgg.le.trans (hg₁.trans (w331226 hG _).le))
  have w005232 : ∀ k a, ∃ n : ℤ, (w657352 G g : E.K) * ((W.coeff k).coeff a : E.K) = n := by
    intro k a
    have w455385 : ((W.coeff k).coeff a : E.K) ∈ (⊥ : IntermediateField ℚ E.K) := hbot ▸ ((W.coeff k).coeff a).2
    exact w453811 w947525 hτ hy w455385 ((w292249 k).2 a)
  choose w313887 w248363 using fun k => w799222 (W.coeff k) (w657352 G g) (w005232 k)
  set m := W.natDegree
  refine ⟨-(∑ k ∈ Finset.range m, w313887 k * X none ^ (m - 1 - k)), ?_⟩
  have hsum : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u⁻¹ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hW
    simpa using hW
  have hmul : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u ^ (m - k) = 0 := by
    have := congrArg (· * u ^ m) hsum
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have w815056 : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : u ^ m = u ^ (m - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel w815056]
    have w752010 : u ≠ 0 := hu0
    rw [e, inv_pow]
    field_simp
  have hlast : aeval z (W.coeff m) = 1 := by
    rw [show W.coeff m = 1 from w295639.coeff_natDegree, map_one]
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, pow_zero, mul_one] at hmul
  simp only [map_neg, map_sum, map_mul, map_pow, aeval_X, w248363]
  have w220495 : ∀ k ∈ Finset.range m, u * ((w657352 G g : E.K) * aeval z (W.coeff k) * z none ^ (m - 1 - k)) =
      (w657352 G g : E.K) * (aeval z (W.coeff k) * u ^ (m - k)) := by
    intro k hk
    have w815056 : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [w815056, pow_succ]
    ring
  rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl w220495, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range m, aeval z (W.coeff k) * u ^ (m - k) = -1 := by linear_combination hmul
  rw [h1]
  ring

theorem w058067 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (P : MvPolynomial ι ℤ) (v : ι → F) (w573381 : ∀ b, w (v b) ≤ 1) : w (aeval v P) ≤ 1 := by
  have := MvPolynomial.eval₂_mem (s := (w306279.v803488.v755979 w).toSubring)
    (f := algebraMap ℤ F) (p := P) (v := v) (fun a _ => by rw [eq_intCast]; exact intCast_mem _ _) w573381
  exact this

end w275913

open w275913 in
theorem w448166 : w212096 := by
  classical
  intro G G' w513829 hT E g r N Λ ξ hF H
  have hG := w513829.1
  have w947525 : v074912.v602443 G := hT.1
  set Z := Finset.univ.filter fun v : v209447 r N => ξ v ≠ 0 with w512847
  have w839725 : g ≤ G' g := by simpa using w967015 w513829 g (n := 0) (by norm_num)
  refine ⟨∏ v ∈ Z, X v, w657352 G g, ?_, ?_, Nat.factorial_pos _, w830159 w513829 g, ?_⟩
  · have hb := v992012.v227210 Z (fun v => (X v : MvPolynomial (v209447 r N) ℤ)) (g := 1) (fun v _ => w721313 v)
    refine hb.mono ?_
    have : Z.card ≤ g := (Finset.card_filter_le _ _).trans (by simpa using hF.2.1)
    omega
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v w573381 => by simpa [w512847] using w573381
  · intro F _ _ x hs hxh w hw hint
    have hxv : ∀ v, ξ v ≠ 0 ↔ x v ≠ 0 := by
      intro v
      constructor
      · intro w573381
        rw [map_prod] at hxh
        simpa using Finset.prod_ne_zero_iff.mp hxh v (by simp [w512847, w573381])
      · intro hxv w573381
        exact hxv (by simpa using hs (X v) (by simpa using w573381))
    obtain ⟨o, ho, hxo, hl⟩ := hint
    by_contra hno
    push_neg at hno
    have w626347 : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
        ∃ l, w (x (some k.1, k.2)) < w (x (some k.1, l)) := by
      intro k hk w713276
      by_contra h
      push_neg at h
      exact hno k.1 ⟨k.2, hk, w713276, h⟩
    choose! ch hch using w626347
    have w938824 : ξ (none, o) ≠ 0 := (hxv _).2 hxo
    set S := w167067 Λ ξ with hS
    have w268958 : ∀ k ∈ S, Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 := fun k hk => ⟨hk.1, (hxv _).1 hk.2⟩
    have hpos : ∀ a : F, a ≠ 0 → 0 < w a := fun a ha =>
      lt_of_le_of_ne (apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr ha))
    have w981456 : ∀ k ∈ S, x (some k.1, ch k) ≠ 0 := by
      intro k hk h0
      have := hch k (w268958 k hk).1 (w268958 k hk).2
      rw [h0, map_zero] at this
      exact absurd this (not_lt.mpr (apply_nonneg w _))
    have w983528 : ∀ k ∈ S, ξ (some k.1, ch k) ≠ 0 := fun k hk => (hxv _).2 (w981456 k hk)
    obtain ⟨j₀, w737203, w868186, w776291, -⟩ := H ⊤ (fun _ => trivial) ⟨o, ho, w938824, fun _ => trivial⟩
    set T := Finset.univ.filter fun k => k ∈ S with hT
    have w172530 : T.Nonempty := ⟨(j₀, w737203), by simp [hT, hS, w167067, w868186, w776291]⟩
    obtain ⟨i, w941877, hmax⟩ :=
      T.exists_max_image (fun k => w (x (some k.1, k.2) / x (some k.1, ch k))) w172530
    have hi : i ∈ S := by simpa [hT] using w941877
    have hmem := v063517 Λ ξ H ho w938824 hi w983528
    have hu0 : aeval (w545595 ξ) (v371670 S o ch i none) ≠ 0 := by
      simpa [v371670] using ⟨hi.2, w983528 i hi⟩
    obtain ⟨P, hP⟩ := w131308 w947525 hG hF S o ch i hu0 hmem
    set Q : MvPolynomial (w274393 r N) ℤ := C ((w657352 G g : ℕ) : ℤ) - X none * P with w880091
    have hQ : aeval (w545595 ξ) (bind₁ (v371670 S o ch i) Q) = 0 := by
      rw [aeval_bind₁]
      simp only [w880091, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast]
      rw [← hP, sub_self]
    have hQx := w909975 hs hxv _ hQ
    rw [aeval_bind₁] at hQx
    simp only [w880091, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast,
      sub_eq_zero] at hQx
    set z' : w274393 r N → F := fun b => aeval (w545595 x) (v371670 S o ch i b) with hz'
    have hxi : x (some i.1, i.2) ≠ 0 := (w268958 i hi).2
    have w544940 : x (some i.1, ch i) ≠ 0 := w981456 i hi
    have w078765 : w (z' none) < 1 := by
      have e : z' none = x (some i.1, i.2) / x (some i.1, ch i) := by simp [hz', v371670, div_eq_mul_inv]
      rw [e, map_div₀]
      exact (div_lt_one (hpos _ w544940)).mpr (hch i (w268958 i hi).1 hxi)
    have w922698 : ∀ b, w (z' b) ≤ 1 := by
      rintro (_ | (l | k))
      · exact w078765.le
      · have e : z' (some (.inl l)) = x (none, l) / x (none, o) := by simp [hz', v371670, div_eq_mul_inv]
        rw [e, map_div₀]
        exact div_le_one_of_le₀ (hl l) (apply_nonneg w _)
      · by_cases hk : k ∈ S
        · have e : z' (some (.inr k)) =
              (x (some k.1, k.2) / x (some k.1, ch k)) / (x (some i.1, i.2) / x (some i.1, ch i)) := by
            simp only [hz', v371670, if_pos hk, map_mul, w016105]
            field_simp
          rw [e, map_div₀]
          exact div_le_one_of_le₀ (hmax k (by simpa [hT] using hk)) (apply_nonneg w _)
        · simp [hz', v371670, hk]
    have w704251 := w058067 w P z' w922698
    have hlt : w (w657352 G g : F) < 1 := by
      rw [hQx, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg w _) w704251).trans_lt w078765
    rw [hw] at hlt
    exact lt_irrefl _ hlt

end w387988.w430892
