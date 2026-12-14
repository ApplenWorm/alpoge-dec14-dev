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
  {G : ℕ → ℕ} {i b : ℕ} {σ : v088177}

private theorem w202754 (c : σ.Γ) : w818322 (ι := σ.w420227) fun _ _ x => v088177.w399135 x c :=
  fun _ _ _ _ f x => v088177.w009146 f x c

private theorem w959903 (c : σ.Γ) (t : σ.w380327) : w818322 (ι := σ.w420227) fun _ _ x => v088177.w136368 x c t :=
  fun _ _ _ _ f x => v088177.w415323 f x c t

private theorem w283048 (c : σ.Γ) :
    w818322 (ι := σ.w420227) fun _ _ x => σ.w673880 (v088177.w399135 x) (v088177.w872776 x) c :=
  v088177.w300038 w202754 (fun t => w959903 σ.w827718 t) c

private theorem w058200 {S : Type} [CommRing S] (f : R →+* S) (E : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y])
    (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) :
    σ.v601116 (fun c => (E c).map (mapRingHom f)) (fun t => (N t).map (mapRingHom f)) c k
        (u.map (mapRingHom f)) (u'.map (mapRingHom f)) ↔
      (E σ.w827718).map (mapRingHom f) ∣ (u * (N (σ.s c 0) ^ (σ.w095456 + 2) * σ.w673880 E N c ^ σ.w095456) ^ k -
        σ.w626054 N c (k * σ.w095456 ^ 2) u' *
          (σ.w779542 E N c * derivative (E σ.w827718) ^ (σ.w095456 - 1)) ^ k).map (mapRingHom f) := by
  simp only [v088177.v601116]
  rw [v088177.w894855, v088177.w085392, v088177.w328116, derivative_map]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

variable (hG : w767388 G)
include hG

private theorem w323389 (h : w405588 ν (G^[i + 10] b) π ρ) {x : σ.w420227 → R} {P E : w244453 σ.w420227}
    (hP : w818322 P) (hE : w818322 E) (hm : (P R x).Monic) (hPs : ν.w284285.size (P R x) ≤ G^[i] b)
    (w845739 : ν.w284285.size (E R x) ≤ G^[i] b) (hd : P B (fun l => ρ (x l)) ∣ E B fun l => ρ (x l)) :
    P A (fun l => π (x l)) ∣ E A fun l => π (x l) := by
  rw [hP R B ρ x, hE R B ρ x] at hd
  rw [hP R A π x, hE R A π x]
  exact h.w097793 hG hm hPs w845739 hd

private theorem w474564 (h : w405588 ν (G^[i + 6] b) π ρ) {x : σ.w420227 → R} {α : Type} [DecidableEq α]
    {d : ℕ} {l : α → v126896 d → σ.w420227} {v : α → w244453 σ.w420227} (w573381 : ∀ a, w818322 (v a))
    (hd : d ≤ G^[i] b) (hx : ∀ w, ν.size (x w) ≤ G^[i] b) (hvs : ∀ a, ν.w284285.size (v a R x) ≤ G^[i] b)
    (H : w693289 (fun a q => ρ (x (l a q))) fun a => v a B fun w => ρ (x w)) :
    w693289 (fun a q => π (x (l a q))) fun a => v a A fun w => π (x w) := by
  have w973590 : (fun a => v a B fun w => ρ (x w)) = fun a => (v a R x).map (mapRingHom ρ) :=
    funext fun a => w573381 a R B ρ x
  have w059865 : (fun a => v a A fun w => π (x w)) = fun a => (v a R x).map (mapRingHom π) :=
    funext fun a => w573381 a R A π x
  rw [w973590] at H
  rw [w059865]
  exact h.v715624 hG hd (fun a q => hx (l a q)) hvs H

theorem w405588.v735209 (h : w405588 ν (G^[i + 40] b) π ρ) (hσ : σ.w841495 (G^[i] b)) {E : σ.Γ → R[X][Y]}
    {N : σ.w380327 → R[X][Y]} (hm : (E σ.w827718).Monic) (hE : ∀ c, ν.w284285.size (E c) ≤ G^[i] b)
    (hN : ∀ t, ν.w284285.size (N t) ≤ G^[i] b) {c : σ.Γ} {k : ℕ} (hk : k ≤ G^[i] b) {u u' : R[X][Y]}
    (hu : ν.w284285.size u ≤ G^[i] b) (hu' : ν.w284285.size u' ≤ G^[i] b)
    (H : σ.v601116 (fun c => (E c).map (mapRingHom ρ)) (fun t => (N t).map (mapRingHom ρ)) c k
      (u.map (mapRingHom ρ)) (u'.map (mapRingHom ρ))) :
    σ.v601116 (fun c => (E c).map (mapRingHom π)) (fun t => (N t).map (mapRingHom π)) c k
      (u.map (mapRingHom π)) (u'.map (mapRingHom π)) := by
  have hp : σ.w095456 ≤ G^[i + 3] b := hσ.w292778 hG
  have w920755 : ν.w284285.size (σ.w673880 E N c) ≤ G^[i + 14] b := hσ.w595977 hG hE hN c
  have hwr : ν.w284285.size (σ.w779542 E N c) ≤ G^[i + 20] b := v088177.w514225 hG hE hN c
  have hA : ν.w284285.size (N (σ.s c 0) ^ (σ.w095456 + 2) * σ.w673880 E N c ^ σ.w095456) ≤ G^[i + 16] b :=
    ν.w284285.v904578 hG
      (hG.up (ν.w284285.v049081 hG (hG.up (hN _) (by omega)) (hG.v749740 (hG.v749740 hp))) (by omega))
      (ν.w284285.v049081 hG w920755 (hG.up hp (by omega)))
  have hB : ν.w284285.size (u * (N (σ.s c 0) ^ (σ.w095456 + 2) * σ.w673880 E N c ^ σ.w095456) ^ k) ≤
      G^[i + 18] b :=
    ν.w284285.v904578 hG (hG.up hu (by omega)) (ν.w284285.v049081 hG hA (hG.up hk (by omega)))
  have hd : k * σ.w095456 ^ 2 ≤ G^[i + 5] b :=
    hG.v904578 (hG.up hk (by omega)) (hG.v049081 hp (hG.v764192 (by norm_num)))
  have hC : ν.w284285.size (σ.w626054 N c (k * σ.w095456 ^ 2) u') ≤ G^[i + 13] b :=
    v088177.w251116 hG (i := i + 5) (fun t => hG.up (hN t) (by omega)) c hd (hG.up hu' (by omega))
  have hD : ν.w284285.size (σ.w779542 E N c * derivative (E σ.w827718) ^ (σ.w095456 - 1)) ≤ G^[i + 21] b :=
    ν.w284285.v904578 hG hwr (hG.up (ν.w284285.v049081 hG (ν.v185148.w264976 hG (hE _))
      (hG.up (hG.v796781 hp) (by omega))) (by omega))
  have hF : ν.w284285.size (u * (N (σ.s c 0) ^ (σ.w095456 + 2) * σ.w673880 E N c ^ σ.w095456) ^ k -
      σ.w626054 N c (k * σ.w095456 ^ 2) u' *
        (σ.w779542 E N c * derivative (E σ.w827718) ^ (σ.w095456 - 1)) ^ k) ≤ G^[i + 30] b :=
    hG.up (ν.w284285.v796781 hG (hG.up hB (by omega))
      (ν.w284285.v904578 hG (hG.up hC (by omega)) (ν.w284285.v049081 hG hD (hG.up hk (by omega))))) (by omega)
  exact (w058200 π E N c k u u').2
    (h.w097793 hG (i := i + 30) hm (hG.up (hE _) (by omega)) hF ((w058200 ρ E N c k u u').1 H))

section Core

variable (h : w405588 ν (G^[i + 60] b) π ρ) (hσ : σ.w841495 (G^[i] b)) {x : σ.w420227 → R}
  (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : v088177.Core fun l => ρ (x l))
include h hσ hx H

private theorem w499637 (c : σ.Γ) :
    w693289 (fun a q => π (x (.irred c a q))) fun a => w134753 (v088177.w399135 (fun l => π (x l)) c)
      (derivative (v088177.w399135 (fun l => π (x l)) c)) (w460232 A σ.w095456 a) %ₘ
        v088177.w399135 (fun l => π (x l)) c := by
  have hE : ν.w284285.size (v088177.w399135 x c) ≤ G^[i + 10] b := hσ.w101137 hG hx c
  have hp : σ.w095456 ≤ G^[i + 3] b := hσ.w292778 hG
  refine w474564 hG (i := i + 42) (h.v105279 hG (by omega)) (l := fun a q => .irred c a q)
    (fun a => ((w202754 c).w134753 (w202754 c).v367928 (w818322.w460232 _ a)).v439107
      (w202754 c) fun _ _ y => v088177.w024196 y c)
    (hG.up (hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) hp) (by omega)) (fun w => hG.up (hx w) (by omega))
    (fun a => ?_) (H.irred c)
  exact ν.v185148.w653387 hG (i := i + 34)
    (ν.w327486 hG (hG.up hE (by omega)) (ν.v185148.w264976 hG hE)
      (ν.w897617 hG (hG.up hp (by omega)) a))
    (hG.up hE (by omega))

private theorem w912801 (c : σ.Γ) :
    v088177.w399135 (fun l => π (x l)) c ∣
      v088177.w136368 (fun l => π (x l)) c (σ.s c 0) * v088177.w062203 (fun l => π (x l)) c -
      derivative (v088177.w399135 (fun l => π (x l)) c) ^ (4 * σ.w095456 + 1) := by
  have hE : ν.w284285.size (v088177.w399135 x c) ≤ G^[i + 10] b := hσ.w101137 hG hx c
  have hp : σ.w095456 ≤ G^[i + 3] b := hσ.w292778 hG
  refine w323389 hG (i := i + 16) (h.v105279 hG (by omega)) (w202754 c)
    (((w959903 c (σ.s c 0)).mul (w818322.w548488 fun q => .unit c q)).v121055
      ((w202754 c).v367928.pow (4 * σ.w095456 + 1))) (v088177.w024196 x c) (hG.up hE (by omega)) ?_
    (H.unit c)
  exact ν.w284285.v796781 hG
    (hG.up (ν.w284285.v904578 hG (hσ.w220935 hG hx c _) (hσ.w515035 hG hx c)) (by omega))
    (ν.w284285.v049081 hG (hG.up (ν.v185148.w264976 hG hE) (by omega))
      (hG.up (hG.v749740 (hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) hp)) (by omega)))

private theorem w238370 (c : σ.Γ) :
    w693289 (fun (_ : Unit) q => π (x (.nonzero c q))) fun _ =>
      (v088177.w872776 (fun l => π (x l)) (σ.s c 0) *
          σ.w673880 (v088177.w399135 (fun l => π (x l))) (v088177.w872776 (fun l => π (x l))) c) %ₘ
        v088177.w197318 (fun l => π (x l)) := by
  have hE : ∀ c, ν.w284285.size (v088177.w399135 x c) ≤ G^[i + 10] b := hσ.w101137 hG hx
  have hN : ∀ t, ν.w284285.size (v088177.w872776 x t) ≤ G^[i + 10] b := hσ.w220935 hG hx σ.w827718
  have hp : σ.w095456 ≤ G^[i + 3] b := hσ.w292778 hG
  have w920755 : ν.w284285.size (σ.w673880 (v088177.w399135 x) (v088177.w872776 x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.w324033 (by omega) le_rfl)).w595977 hG hE hN c
  refine w474564 hG (i := i + 33) (h.v105279 hG (by omega)) (α := Unit) (l := fun _ q => .nonzero c q)
    (fun _ => ((w959903 σ.w827718 (σ.s c 0)).mul (w283048 c)).v439107
      (w202754 σ.w827718) fun _ _ y => v088177.w024196 y σ.w827718)
    (hG.up (hG.v904578 (hG.v764192 (i := i + 2) (by norm_num)) (hG.v049081 hp (hG.v764192 (i := i + 1) (by norm_num))))
      (by omega))
    (fun w => hG.up (hx w) (by omega)) (fun _ => ?_) (H.nonzero c)
  exact ν.v185148.w653387 hG (i := i + 25)
    (ν.w284285.v904578 hG (hG.up (hN _) (by omega)) w920755) (hG.up (hE _) (by omega))

private theorem w354450 :
    v088177.w197318 (fun l => π (x l)) ∣
        v088177.w872776 (fun l => π (x l)) (σ.s σ.w827718 1) -
          C X * v088177.w872776 (fun l => π (x l)) (σ.s σ.w827718 0) ∧
      v088177.w197318 (fun l => π (x l)) ∣
        v088177.w872776 (fun l => π (x l)) (σ.s σ.w827718 2) -
          Y * v088177.w872776 (fun l => π (x l)) (σ.s σ.w827718 0) := by
  have hE : ν.w284285.size (v088177.w197318 x) ≤ G^[i + 10] b := hσ.w101137 hG hx _
  have hN : ∀ t, ν.w284285.size (v088177.w872776 x t) ≤ G^[i + 10] b := hσ.w220935 hG hx σ.w827718
  constructor
  · refine w323389 hG (i := i + 12) (h.v105279 hG (by omega)) (w202754 σ.w827718)
      ((w959903 _ (σ.s σ.w827718 1)).v121055 (w818322.w822601.mul (w959903 _ (σ.s σ.w827718 0))))
      (v088177.w024196 x _) (hG.up hE (by omega)) ?_ H.w514982
    exact ν.w284285.v796781 hG (hG.up (hN _) (by omega))
      (ν.w284285.v904578 hG (ν.v185148.w655083 hG (ν.w610292 hG (i := i + 9))) (hN _))
  · refine w323389 hG (i := i + 12) (h.v105279 hG (by omega)) (w202754 σ.w827718)
      ((w959903 _ (σ.s σ.w827718 2)).v121055 (w818322.w063560.mul (w959903 _ (σ.s σ.w827718 0))))
      (v088177.w024196 x _) (hG.up hE (by omega)) ?_ H.w983083
    exact ν.w284285.v796781 hG (hG.up (hN _) (by omega))
      (ν.w284285.v904578 hG (ν.v185148.w610292 hG (i := i + 9)) (hN _))

private theorem w091005 (c : σ.Γ) :
    v088177.w197318 (fun l => π (x l)) ∣
      σ.w626054 (v088177.w872776 (fun l => π (x l))) c σ.w095456 (v088177.w399135 (fun l => π (x l)) c) := by
  have hE : ∀ c, ν.w284285.size (v088177.w399135 x c) ≤ G^[i + 10] b := hσ.w101137 hG hx
  refine w323389 hG (i := i + 18) (h.v105279 hG (by omega)) (w202754 σ.w827718)
    (v088177.w641383 (fun t => w959903 σ.w827718 t) (w202754 c) c σ.w095456)
    (v088177.w024196 x _) (hG.up (hE _) (by omega)) ?_ (H.eqn c)
  exact v088177.w251116 hG (hσ.w220935 hG hx σ.w827718) c (hG.up (hσ.w292778 hG) (by omega)) (hE c)

private theorem w299910 (c : σ.Γ) (t : σ.w380327) :
    σ.v601116 (v088177.w399135 (fun l => π (x l))) (v088177.w872776 (fun l => π (x l))) c (σ.wt t)
      (v088177.w872776 (fun l => π (x l)) t) (v088177.w136368 (fun l => π (x l)) c t) := by
  have w973590 : v088177.w399135 (fun l => ρ (x l)) = fun c => (v088177.w399135 x c).map (mapRingHom ρ) :=
    funext fun c => v088177.w009146 ρ x c
  have w354928 : v088177.w872776 (fun l => ρ (x l)) = fun t => (v088177.w872776 x t).map (mapRingHom ρ) :=
    funext fun t => v088177.w415323 ρ x _ t
  have w059865 : v088177.w399135 (fun l => π (x l)) = fun c => (v088177.w399135 x c).map (mapRingHom π) :=
    funext fun c => v088177.w009146 π x c
  have w145995 : v088177.w872776 (fun l => π (x l)) = fun t => (v088177.w872776 x t).map (mapRingHom π) :=
    funext fun t => v088177.w415323 π x _ t
  have H' := H.transition c t
  rw [w973590, w354928, v088177.w415323] at H'
  rw [w059865, w145995, v088177.w415323]
  exact (h.v105279 hG (i := i + 50) (by omega)).v735209 hG (i := i + 10) (hσ.mono (hG.w324033 (by omega) le_rfl))
    (v088177.w024196 x _) (hσ.w101137 hG hx) (hσ.w220935 hG hx _) (hG.up (hσ.weight t) (by omega))
    (hσ.w220935 hG hx _ t) (hσ.w220935 hG hx c t) H'

private theorem w127131 (k : Fin 2) (j : Fin 3) :
    v088177.w197318 (fun l => π (x l)) ∣
      v088177.w872776 (fun l => π (x l)) (σ.s (σ.base k) j) ^ (4 * σ.w095456 + 1) -
      ∑ k', σ.w626054 (v088177.w872776 (fun l => π (x l))) (σ.base k') (3 * σ.w095456 + 1)
          (v088177.w317416 (fun l => π (x l)) k j k') *
        (v088177.w872776 (fun l => π (x l)) (σ.s (σ.base k') 0) *
          σ.w673880 (v088177.w399135 (fun l => π (x l))) (v088177.w872776 (fun l => π (x l))) (σ.base k')) := by
  have hE : ∀ c, ν.w284285.size (v088177.w399135 x c) ≤ G^[i + 10] b := hσ.w101137 hG hx
  have hN : ∀ t, ν.w284285.size (v088177.w872776 x t) ≤ G^[i + 10] b := hσ.w220935 hG hx σ.w827718
  have hp : σ.w095456 ≤ G^[i + 3] b := hσ.w292778 hG
  have w920755 : ∀ c, ν.w284285.size (σ.w673880 (v088177.w399135 x) (v088177.w872776 x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.w324033 (by omega) le_rfl)).w595977 hG hE hN
  have h3 : 3 * σ.w095456 + 1 ≤ G^[i + 10] b :=
    hG.up (hG.v749740 (hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) hp)) (by omega)
  refine w323389 hG (i := i + 28) (h.v105279 hG (by omega)) (w202754 σ.w827718)
    (((w959903 _ (σ.s (σ.base k) j)).pow (4 * σ.w095456 + 1)).v121055 (w818322.v078602 Finset.univ fun k' _ =>
      (v088177.w641383 (fun t => w959903 σ.w827718 t) (w818322.w548488 fun q => .cover k j k' q)
        (σ.base k') (3 * σ.w095456 + 1)).mul ((w959903 _ (σ.s (σ.base k') 0)).mul (w283048 (σ.base k')))))
    (v088177.w024196 x _) (hG.up (hE _) (by omega)) ?_ (H.cover k j)
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ G^[i + 26] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.v764192 (by norm_num)
  refine ν.w284285.v796781 hG (hG.up (ν.w284285.v049081 hG (hN _)
    (hG.up (hG.v749740 (hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) hp)) (by omega))) (by omega))
    (ν.w284285.v812981 hG hcard fun k' _ => ?_)
  exact ν.w284285.v904578 hG
    (hG.up (v088177.w251116 hG hN (σ.base k') h3 (hσ.w463980 hG hx k j k')) (by omega))
    (ν.w284285.v904578 hG (hG.up (hN _) (by omega)) (w920755 _))

private theorem w665230 : σ.w762517 (v088177.w399135 (fun l => π (x l))) (v088177.w872776 (fun l => π (x l))) := by
  have hN : ∀ t, ν.w284285.size (v088177.w872776 x t) ≤ G^[i + 10] b := hσ.w220935 hG hx σ.w827718
  have hE : ν.w284285.size (v088177.w197318 x) ≤ G^[i + 10] b := hσ.w101137 hG hx _
  have hp : σ.w095456 ≤ G^[i + 3] b := hσ.w292778 hG
  have hn : ∀ {e : ℕ}, e ≤ 1000 → e ≤ G^[i + 10] b := fun he => hG.v764192 (i := i + 8) he
  refine w323389 hG (i := i + 19) (h.v105279 hG (by omega)) (w202754 σ.w827718)
    (((w959903 _ (σ.s (σ.base 1) 0)).pow 19).v121055
      (((w959903 _ (σ.inf 0)).mul ((w959903 _ (σ.s σ.w827718 0)).pow 9)).add
        ((w959903 _ (σ.inf 1)).mul (((w959903 _ (σ.s σ.w827718 0)).pow 8).mul
          ((w202754 σ.w827718).v367928.pow (4 * σ.w095456))))))
    (v088177.w024196 x _) (hG.up hE (by omega)) ?_ H.inf
  exact ν.w284285.v796781 hG (hG.up (ν.w284285.v049081 hG (hN _) (hn (by norm_num))) (by omega))
    (hG.up (ν.w284285.v707039 hG
      (hG.up (ν.w284285.v904578 hG (hG.up (hN _) (by omega)) (ν.w284285.v049081 hG (hN _) (hn (by norm_num))))
        (by omega))
      (ν.w284285.v904578 hG (hG.up (hN _) (by omega)) (ν.w284285.v904578 hG
        (hG.up (ν.w284285.v049081 hG (hN _) (hn (by norm_num))) (by omega))
        (ν.w284285.v049081 hG (ν.v185148.w264976 hG hE)
          (hG.up (hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) hp) (by omega))))))
      (by omega))

end Core

theorem w405588.v537254 (h : w405588 ν (G^[i + 60] b) π ρ) (hσ : σ.w841495 (G^[i] b)) {x : σ.w420227 → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : v088177.Core fun l => ρ (x l)) : v088177.Core fun l => π (x l) :=
  ⟨w499637 hG h hσ hx H, w912801 hG h hσ hx H, w238370 hG h hσ hx H, (w354450 hG h hσ hx H).1,
    (w354450 hG h hσ hx H).2, w091005 hG h hσ hx H, w299910 hG h hσ hx H, w127131 hG h hσ hx H,
    w665230 hG h hσ hx H⟩

end w439130.w250134
