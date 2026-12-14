module
public import P.M92014
public import P.M00009
public import P.M16532

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : v100803 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {σ : v088177}

private theorem w265188 {S : Type} [CommRing S] (f : R →+* S) (x : σ.w420227 → R) (t : σ.w380327) :
    v088177.w872776 (fun l => f (x l)) t %ₘ v088177.w197318 (fun l => f (x l)) =
      (v088177.w872776 x t %ₘ v088177.w197318 x).map (mapRingHom f) := by
  simp only [v088177.w872776, v088177.w197318]
  rw [v088177.w415323, v088177.w009146, map_modByMonic _ (v088177.w024196 x _)]

include hG

theorem w405588.v457027 (h : w405588 ν (G^[i + 30] b) π ρ) (hσ : σ.w841495 (G^[i] b)) {x : σ.w420227 → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {α : Type} [DecidableEq α] {d : ℕ} (hd : d ≤ G^[i] b) {e : α → σ.w380327}
    {L : α → v126896 d → R} (hL : ∀ a q, ν.size (L a q) ≤ G^[i] b)
    (H : v088177.v754733 (fun l => ρ (x l)) e fun a q => ρ (L a q)) :
    v088177.v754733 (fun l => π (x l)) e fun a q => π (L a q) := by
  have w573381 : ∀ a, ν.w284285.size (v088177.w872776 x (e a) %ₘ v088177.w197318 x) ≤ G^[i + 18] b := fun a =>
    ν.v185148.w653387 hG (hσ.w220935 hG hx _ _) (hσ.w101137 hG hx _)
  have H' := (h.v105279 hG (i := i + 18 + 6) (by omega)).v715624 hG (hG.up hd (by omega))
    (fun a q => hG.up (hL a q) (by omega)) w573381 (by simpa only [v088177.v754733, w265188] using H)
  simpa only [v088177.v754733, w265188] using H'

theorem w405588.v248312 (h : w405588 ν (G^[i + 40] b) π ρ) (hσ : σ.w841495 (G^[i] b)) {β : w609803 σ}
    (hβ : β.w841495 (G^[i] b)) {x : σ.w420227 → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {y : β.w204133 → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) (H : w609803.v782116 (fun l => ρ (y l)) fun l => ρ (x l)) :
    w609803.v782116 (fun l => π (y l)) fun l => π (x l) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H
  have hm := v088177.w024196 x σ.w827718
  have hP : ν.w284285.size (v088177.w197318 x) ≤ G^[i + 10] b := hσ.w101137 hG hx _
  have hN : ∀ t, ν.w284285.size (v088177.w872776 x t) ≤ G^[i + 10] b := hσ.w220935 hG hx _
  have hp := hβ.w902539 hG hy
  have hF : ∀ k, ν.w284285.size (C (w609803.w270279 y - C (w609803.w527508 y k))) ≤ G^[i + 6] b :=
    fun k => ν.v185148.w655083 hG (ν.v185148.v796781 hG hp (ν.w655083 hG (hG.up (hy _) (by omega))))
  have hr : (Finset.univ : Finset (Fin β.r)).card ≤ G^[i + 6] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up hβ.values (by omega)
  have hde : β.d ≤ G^[i + 3] b := hG.up hβ.degree (by omega)
  have hpd : σ.w095456 * β.d ≤ G^[i + 4] b := hG.v904578 (hσ.w292778 hG) hde
  refine ⟨⟨?_, fun k e => ?_, fun k => ?_⟩, fun k l w794563 => ?_⟩
  · have hE : ν.w284285.size ((∏ k, C (w609803.w270279 y - C (w609803.w527508 y k))) *
        v088177.w872776 x (σ.s σ.w827718 0) ^ β.m - v088177.w872776 x β.eta *
        (C (derivative (w609803.w270279 y)) * derivative (v088177.w197318 x) ^ σ.w095456)) ≤
        G^[i + 18] b := by
      refine ν.w284285.v796781 hG (hG.up (ν.w284285.v904578 hG (hG.up (ν.w284285.v094816 hG hr fun k _ => hF k) (by omega))
        (ν.w284285.v049081 hG (hN _) (hG.up hβ.eta (by omega)))) (by omega)) (ν.w284285.v904578 hG
        (hG.up (hN _) (by omega)) (ν.w284285.v904578 hG (hG.up (ν.v185148.w655083 hG (ν.w264976 hG hp)) (by omega))
        (ν.w284285.v049081 hG (ν.v185148.w264976 hG hP) (hG.up (hσ.w292778 hG) (by omega)))))
    have hd := (h.v105279 hG (i := i + 18 + 10) (by omega)).w097793 hG hm (hG.up hP (by omega)) hE
      (by simpa only [v088177.w197318, v088177.w872776, v088177.w009146, v088177.w415323,
        w609803.w926879, w609803.w527508, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h1)
    simpa only [v088177.w197318, v088177.w872776, v088177.w009146, v088177.w415323,
        w609803.w926879, w609803.w527508, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have he : e.val + 1 ≤ G^[i + 4] b := by have := e.isLt; omega
    have hE : ν.w284285.size (C (w609803.w270279 y - C (w609803.w527508 y k)) *
        v088177.w872776 x (β.bot k e) - v088177.w872776 x (β.top k e) * v088177.w872776 x β.eta ^ (e.val + 1)) ≤
        G^[i + 13] b := by
      refine ν.w284285.v796781 hG (hG.up (ν.w284285.v904578 hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.w284285.v904578 hG (hG.up (hN _) (by omega)) (ν.w284285.v049081 hG (hN _) (hG.up he (by omega))))
    have hd := (h.v105279 hG (i := i + 13 + 10) (by omega)).w097793 hG hm (hG.up hP (by omega)) hE
      (by simpa only [v088177.w197318, v088177.w872776, v088177.w009146, v088177.w415323,
        w609803.w926879, w609803.w527508,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h2 k e)
    simpa only [v088177.w197318, v088177.w872776, v088177.w009146, v088177.w415323,
        w609803.w926879, w609803.w527508,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hc : (Finset.univ : Finset (Fin (σ.w095456 * β.d))).card ≤ G^[i + 12] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hG.up hpd (by omega)
    have hE : ν.w284285.size (v088177.w872776 x (σ.s σ.w827718 0) ^ β.M -
        (C (w609803.w270279 y - C (w609803.w527508 y k)) * v088177.w872776 x (β.w610401 k) +
          ∑ e, v088177.w872776 x (β.w129921 k e) * (v088177.w872776 x (β.top k e) * v088177.w872776 x (β.bot k e)))) ≤
        G^[i + 15] b := by
      refine ν.w284285.v796781 hG (hG.up (ν.w284285.v049081 hG (hN _) (hG.up hβ.w096180 (by omega))) (by omega))
        (ν.w284285.v707039 hG (hG.up (ν.w284285.v904578 hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.w284285.v812981 hG hc fun e _ => ν.w284285.v904578 hG (hG.up (hN _) (by omega))
          (ν.w284285.v904578 hG (hN _) (hN _))))
    have hd := (h.v105279 hG (i := i + 15 + 10) (by omega)).w097793 hG hm (hG.up hP (by omega)) hE
      (by simpa only [v088177.w197318, v088177.w872776, v088177.w009146, v088177.w415323,
        w609803.w926879, w609803.w527508, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h3 k)
    simpa only [v088177.w197318, v088177.w872776, v088177.w009146, v088177.w415323,
        w609803.w926879, w609803.w527508, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hz : ν.size ((y (.value k) - y (.value l)) * y (.inverse k l)) ≤ G^[i + 2] b :=
      ν.v904578 hG (ν.v796781 hG (hy _) (hy _)) (hG.up (hy _) (by omega))
    have hk := (h.v105279 hG (i := i + 2 + 1) (by omega)).eq hG hz (ν.v207317 hG)
      (by rw [map_mul, map_sub, map_one]; exact h4 k l w794563)
    rw [map_mul, map_sub, map_one] at hk
    exact hk

end w439130.w250134
