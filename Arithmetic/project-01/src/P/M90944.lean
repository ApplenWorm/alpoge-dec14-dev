module

public import P.M64898
public import P.M79960

noncomputable section

namespace w439130.w611278.w960669.w795571

open MvPolynomial w439130.V.w618655 Fintype w364882.w006047 w673210

public theorem w223371 : w673210 := by
  intro hW G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u Z hw hcard hX cone
  classical
  obtain ⟨⟨⟨w571516, w890316, -, -, w362630, w951566, -, -, -, -, -, -⟩, -⟩, -, -, -, -, -⟩ := id hT
  obtain ⟨c0, hc0⟩ := hW E.K L s ρ n ι α β w θ u Z hX cone
  let E' : w198150 := w198150.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i))
    (w827218.w682649 E L Z hX).1
  set lt : Option ι → L := w827218.w223371 Z w with hlt
  set d := cone.F.natDegree with hd
  have hs : 2 ≤ s := by have := cone.size.1; have := cone.ne_zero.1; have := cone.ne_zero.2.1; omega
  have hds : d ≤ s := cone.size.2.1.1
  have hns : n ≤ s := by have := cone.size.1; omega
  have w391614 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have w600165 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w570746 : (s + 2) ^ 3 = s * (s * s) + 6 * (s * s) + 12 * s + 8 := by ring
  have h0 : w854558 s E'.y 0 := by
    refine ⟨X none, fun h => ?_, w814784 (by omega) (w721313 none), by simp⟩
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    simp at h1
  have hy1 : ∀ i, w854558 (G s) E'.y (E'.y i) := (w571516 E' s 0 0 h0 h0).2.2.2.2.1
  have w984976 : ∀ o, w854558 (G s) E'.y (lt o) := by
    rintro (_ | l)
    · exact hy1 none
    · exact w077248 (hG.v269580 s).le (w628063 Z (hw.2.2 l))
  have w365541 : ∀ j, w854558 (G (G s)) E'.y (w762582 cone j) := by
    intro j
    have w340144 : ∀ q, v992012 (ρ + 3) (w335257 ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q => by
      simp only [w335257]
      exact w814784 (by omega)
        (w248387 (w248387 (w248387 (w721313 _) (w721313 _)) (w266155 (w721313 _) ρ))
          (w721313 _))
    have w220495 : ∀ q, v992012 (s + (ρ + 3)) (C (cone.ℓ j q) * w335257 ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q =>
      w248387 (w191211 _ (by have := cone.size.2.2.1 j q; have := @Nat.lt_two_pow_self s; omega)) (w340144 q)
    have hsum := ((w951798 (Option ι) (β × α × α) (s + (ρ + 3)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ _ fun q _ => w220495 q).1
    refine (w890316 E' (G s) (Option ι)).1 lt _ w984976 ⟨_, 1, w814784 ?_ hsum, ?_, by simp, ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      have hc3 : Fintype.card β * (Fintype.card α * Fintype.card α) ≤ s * (s * s) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      nlinarith [hc3, w600165, w570746, w391614]
    · simpa using w191211 (σ := Option ι) (g := G s) 1 (by simp [Nat.one_le_two_pow])
    · simp [w762582, w827218.w382262, w335257, hlt]
  have hden : aeval lt (rename some cone.den) = algebraMap E.K L (aeval w cone.den) := by
    rw [aeval_rename, show lt ∘ some = algebraMap E.K L ∘ w from rfl, aeval_algebraMap_apply]
  have w462571 : ∀ i ≤ s, w854558 (G (G s)) E'.y (cone.y ^ i) := by
    intro i hi
    have his : i * s ≤ G s := by
      have : i * s ≤ s * s := Nat.mul_le_mul_right s hi
      nlinarith [w600165, w570746, w391614]
    refine (w890316 E' (G s) (Option ι)).1 lt _ w984976 ⟨cone.Y ^ i, (rename some cone.den) ^ i,
      w814784 his (w266155 cone.size.2.2.2.1 i), w814784 his (w266155
        ((w951798 ι (Option ι) s s cone.den cone.den).2.2.2.2.2.2.2.2.2.1 cone.size.2.2.2.2 some) i), ?_, ?_⟩
    · rw [map_pow, hden]
      exact pow_ne_zero _ ((map_ne_zero _).2 cone.ne_zero.2.2)
    · rw [map_pow, map_pow, hden, ← mul_pow, cone.w151690.1]
  set g2 := G (G s) with hg2
  have w344415 : s + 2 ≤ g2 := hG.w877084 2 s
  have hτ : Fintype.card E'.τ ≤ g2 := by
    change Fintype.card (Option E.τ) ≤ g2
    rw [Fintype.card_option]
    have := hw.1
    omega
  have hFc : E'.w889322 g2 (w762582 cone) := ⟨hτ, by rw [Fintype.card_fin]; omega, w365541⟩
  have w164261 : E'.w889322 g2 (fun i : Fin d => cone.y ^ (i : ℕ)) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun i => w462571 i (by have := i.2; omega)⟩
  have w498893 : ∀ o, w854558 g2 E'.y (lt o) := fun o => w077248 (hG.v269580 _).le (w984976 o)
  obtain ⟨F', w096776, w687721, w056753⟩ := w474371 cone
  have hmem : ∀ o, lt o ∈ Submodule.span (gen (w762582 cone)) (Set.range fun i : Fin d => cone.y ^ (i : ℕ)) :=
    fun o => v093863 _ w096776 w687721 w056753 (cone.w151690.2 o)
  choose a ha hx using fun o =>
    w951566 E' g2 (Fin (n + 2)) (Fin d) (w762582 cone) _ (lt o) hFc w164261 (w498893 o) (hmem o)
  have w049241 : E'.w889322 (G g2) (w762582 cone) := ⟨hFc.1.trans (hG.v269580 _).le, hFc.2.1.trans (hG.v269580 _).le,
    fun j => w077248 (hG.v269580 _).le (hFc.2.2 j)⟩
  choose p q hp hq w190203 hpq using fun o j =>
    w362630 E' (G g2) (Fin (n + 2)) (w762582 cone) (a o j) w049241 (ha o j).2 (ha o j).1
  obtain ⟨D₀, w324359, w916495, w468801, w341762, w759487⟩ := w181075 (w762582 cone) cone.y lt a p q hp hq w190203 hpq hx
  have hN : Fintype.card (Option ι) * d + 1 ≤ G^[4] s := by
    have h1 : Fintype.card (Option ι) * d + 1 ≤ G s := by
      rw [Fintype.card_option]
      have := hw.2.1
      have : (Fintype.card ι + 1) * d ≤ (s + 1) * s := Nat.mul_le_mul (by omega) hds
      nlinarith [w600165, w570746, w391614]
    exact h1.trans (hG.w324033 (i := 1) (by norm_num) le_rfl)
  have w504046 : G (G g2) = G^[4] s := rfl
  have w619423 : (Fintype.card (Option ι) * d + 1) * G (G g2) + d ≤ G^[2000] s := by
    rw [w504046]
    exact hG.up (hG.v707039 (hG.up (hG.v904578 hN le_rfl) (by norm_num : 5 ≤ 6))
      (hds.trans (hG.w016201 6 s))) (by norm_num)
  set m := D₀.totalDegree with hm
  have w564942 : homogeneousComponent m D₀ ≠ 0 := w321573 w341762
  have w706330 : (homogeneousComponent m D₀).IsHomogeneous m := homogeneousComponent_isHomogeneous m D₀
  have w378312 : (homogeneousComponent m D₀).totalDegree = m := w706330.totalDegree w564942
  set κ : Fin (n + 2) → E.K := fun j => w827218.w382262 cone.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
    with hκ
  have w741467 : w762582 cone = fun j => Z * algebraMap E.K L (κ j) := funext (w250619 cone)
  refine ⟨homogeneousComponent m D₀, fun o => v820865 cone.wt (m + o.elim 1 fun _ => 0) (w324359 o),
    w814784 w619423 (w503688 w916495 m), fun o => ?_, w564942, by rw [w378312]; exact w706330,
    fun o i => ?_, fun o => ?_⟩
  · have h1 := w449356 (wt := cone.wt) (j := m + o.elim 1 fun _ => 0) (w468801 o)
    exact ⟨h1.1.trans w619423, fun k => w814784 w619423 (h1.2 k)⟩
  · rw [w844240]
    split_ifs with hi
    · right
      exact ⟨_, by rw [w378312, mul_comm i, Nat.sub_add_cancel hi], homogeneousComponent_isHomogeneous _ _⟩
    · left; rfl
  · have w605702 : lt o = Z ^ (o.elim 1 fun _ => 0) * algebraMap E.K L (o.elim 1 w) := by
      cases o <;> simp [hlt, w827218.w223371]
    have h1 := w759487 o
    rw [w741467, hc0, w605702] at h1
    have h2 := w282655 hX κ c0 (o.elim 1 w) cone.wt (o.elim 1 fun _ => 0) m D₀ (w324359 o) h1
    rw [w021680, w741467, hc0, w605702]
    exact h2

end w439130.w611278.w960669.w795571
