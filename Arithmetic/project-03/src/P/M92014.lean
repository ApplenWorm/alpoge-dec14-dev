module
public import P.M24525
public import P.M31713

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R : Type} [CommRing R] {ν : v100803 R} {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {σ : v088177}
include hG

namespace v088177.w841495

section Point
variable (h : σ.w841495 (G^[i] b)) {x : σ.w420227 → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b)
include h hx

theorem w101137 (c : σ.Γ) : ν.w284285.size (v088177.w399135 x c) ≤ G^[i + 10] b :=
  hG.up (ν.w126988 hG (h.w292778 hG) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem w220935 (c : σ.Γ) (t : σ.w380327) : ν.w284285.size (v088177.w136368 x c t) ≤ G^[i + 10] b :=
  hG.up (ν.w870545 hG (h.w963786 hG t) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem w515035 (c : σ.Γ) : ν.w284285.size (v088177.w062203 x c) ≤ G^[i + 10] b :=
  hG.up (ν.w870545 hG (hG.v707039 (h.w292778 hG) (hG.v764192 (i := i + 1) (by norm_num)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

theorem w463980 (k : Fin 2) (j : Fin 3) (k' : Fin 2) :
    ν.w284285.size (v088177.w317416 x k j k') ≤ G^[i + 10] b :=
  hG.up (ν.w870545 hG (hG.v749740 (hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) (h.w292778 hG)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

end Point

end v088177.w841495

theorem v088177.w251116 {N : σ.w380327 → R[X][Y]} (hN : ∀ t, ν.w284285.size (N t) ≤ G^[i] b) (c : σ.Γ) {d : ℕ}
    (hd : d ≤ G^[i] b) {q : R[X][Y]} (hq : ν.w284285.size q ≤ G^[i] b) :
    ν.w284285.size (σ.w626054 N c d q) ≤ G^[i + 8] b :=
  ν.w231099 hG hd hq (hN _) (hN _) (hN _)

theorem v088177.w841495.w595977 (h : σ.w841495 (G^[i] b)) {E : σ.Γ → R[X][Y]} {N : σ.w380327 → R[X][Y]}
    (hE : ∀ c, ν.w284285.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.w284285.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.w284285.size (σ.w673880 E N c) ≤ G^[i + 14] b :=
  hG.up (v088177.w251116 (i := i + 4) hG (fun t => hG.up (hN t) (by omega)) c
    (hG.v796781 (hG.up (h.w292778 hG) (by omega))) (ν.v185148.w264976 hG (hE c))) (by omega)

theorem v088177.w514225 {E : σ.Γ → R[X][Y]} {N : σ.w380327 → R[X][Y]}
    (hE : ∀ c, ν.w284285.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.w284285.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.w284285.size (σ.w779542 E N c) ≤ G^[i + 20] b :=
  ν.w327486 hG (hE _) (hN _) (hN _)

theorem w609803.w841495.w902539 {β : w609803 σ} (h : β.w841495 (G^[i] b)) {y : β.w204133 → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) : ν.v185148.size (w609803.w270279 y) ≤ G^[i + 5] b := by
  unfold w609803.w270279
  have hd : (Finset.univ : Finset (Fin β.d)).card ≤ G^[i + 1] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up h.degree (by omega)
  have hs := ν.v185148.v812981 hG hd fun j _ =>
    ν.w795537 hG (hG.up (i := i) (j.isLt.le.trans h.degree) le_rfl) (hy (.coeff j))
  have hp := ν.v185148.v049081 hG (ν.w610292 hG (i := i)) (hG.up h.degree (by omega))
  exact hG.up (ν.v185148.v707039 hG hp (hG.up hs (by omega))) (by omega)

end w439130.w250134
