module
public import P.M68380

@[expose] public section

noncomputable section
namespace w439130.w056610.w659653

open w351061 MvPolynomial w439130.V w439130.V.w618655

theorem w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {p : MvPolynomial σ ℤ} (hp : v992012 g p) :
    v992012 g' p := by
  exact ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w326829 {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w713276, heq⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, w713276, heq⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w795045 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : w906782 g P T m k f) : w906782 g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hsize, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => w211533 h (halg b), fun j => w586498 h (hg j)⟩,
    hsize.trans h, fun i => w326829 h (hq i)⟩

theorem w501049 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : w461013 g P m k f) : w461013 g' P m k f := by
  obtain ⟨t, ht, u, hu, hframe⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => w326829 h (hu l), hframe⟩

end w439130.w056610.w659653
