module

public import P.M63361
import P.M80901

@[expose] public section

open Finset Filter Topology

namespace w357961

theorem w925934 {Λ : Type} [Fintype Λ] (pos : Λ → v297605) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (c : Bool → Bool → Λ)
    (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
    (hΛ : ∀ p i, |pos p i| ≤ R) :
    ∃ γ > 0, ∀ {P : Type} (G : w615083 P) (ι : Λ → P),
      (∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) →
        G.d (ι p) (ι q) ≤ dist (pos p) (pos q)) →
      4 * √2 * R - γ ≤
        G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)) →
      ∃ Φ : v297605 → P, (∀ a a' : v297605, (∀ i, |a i| ≤ R) → (∀ i, |a' i| ≤ R) →
          G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) ∧
        ∀ a : v297605, (∀ i, |a i| ≤ R) → ∀ p : Λ, |G.d (Φ a) (ι p) - dist a (pos p)| ≤ κ := by
  have w239942 (x y : v297605) : dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1), sq_abs (x 0 - y 0),
      sq_abs (x 1 - y 1)]
  by_contra! H
  choose P G ι hs hd hΦ using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  choose a ha p hp using fun n =>
    hΦ n _ fun a a' ha ha' => w596697.w199237.w088946 hR hc (hs n) ha ha'
  obtain ⟨q, hq⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)
    (P := fun q n => p n = q)).1 (.of_forall fun n => ⟨_, rfl⟩)
  have ht (i : Fin 2) : ∃ t ∈ Set.Icc (-R) R, Tendsto (a · i) (hyperfilter ℕ) (𝓝 t) := by
    obtain ⟨t, htm, w082701⟩ := isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map (a · i))
      (by
        rw [Ultrafilter.coe_map]
        exact tendsto_principal.2 (.of_forall fun n => abs_le.1 (ha n i)))
    exact ⟨t, htm, by rwa [Ultrafilter.coe_map] at w082701⟩
  choose t htm w630299 using ht
  obtain ⟨b, hb, hab⟩ : ∃ b : v297605, (∀ i, |b i| ≤ R) ∧
      ∀ i, Tendsto (a · i) (hyperfilter ℕ) (𝓝 (b i)) :=
    ⟨WithLp.toLp 2 t, fun i => abs_le.2 (htm i), w630299⟩
  have hlim := (((((hab 0).sub_const (b 0)).abs.add ((hab 1).sub_const (b 1)).abs).const_mul 2).add
    ((w596697.w065132 hR hc G ι hs hd hb (hΛ q)).sub_const (dist b (pos q))).abs)
  simp only [sub_self, abs_zero, add_zero, mul_zero] at hlim
  obtain ⟨n, hn, hpn⟩ := ((hlim.eventually (gt_mem_nhds hκ)).and hq).exists
  have hpq := hp n
  rw [hpn] at hpq
  have h1 := w596697.w199237.w088946 hR hc (hs n) (ha n) hb
  set Φ := w596697.v054334 (G n) (fun i j => ι n (c i j)) R
  have := (G n).w707229 (Φ (a n)) (Φ b) (ι n q)
  have := (G n).w707229 (Φ b) (Φ (a n)) (ι n q)
  have := (G n).v866139 (Φ (a n)) (Φ b)
  have := dist_triangle (a n) b (pos q)
  have := dist_triangle b (a n) (pos q)
  have := dist_comm (a n) b
  have := w239942 (a n) b
  have := abs_le.1 (le_refl |(G n).d (Φ b) (ι n q) - dist b (pos q)|)
  exact hpq.not_ge ((abs_le.2 ⟨by linarith, by linarith⟩).trans hn.le)

end w357961
