module
public import P.M87544
public import P.M83552

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {ι : Type} {σ : v088177} {R S : Type} [CommRing R] [CommRing S]

namespace v088177

theorem w234588 (σ : v088177) : 8 ≤ σ.w095456 := by
  have := σ.two_le
  unfold w095456
  omega

theorem w024196 (x : σ.w420227 → R) (c : σ.Γ) : (w399135 x c).Monic :=
  w896318 _

theorem w724366 [Nontrivial R] (x : σ.w420227 → R) (c : σ.Γ) :
    (w399135 x c).natDegree = σ.w095456 :=
  w424228 _

theorem w614655 (x : σ.w420227 → R) (c : σ.Γ) : w856334 σ.w095456 (w399135 x c) :=
  w201554 _

theorem w315895 (x : σ.w420227 → R) (c : σ.Γ) (s : σ.w380327) :
    w856334 (σ.wt s * σ.w095456 ^ 2) (w136368 x c s) :=
  w096936 _

theorem w009146 (f : R →+* S) (x : σ.w420227 → R) (c : σ.Γ) :
    w399135 (fun l => f (x l)) c = (w399135 x c).map (mapRingHom f) :=
  w004193 f _

theorem w415323 (f : R →+* S) (x : σ.w420227 → R) (c : σ.Γ) (s : σ.w380327) :
    w136368 (fun l => f (x l)) c s = (w136368 x c s).map (mapRingHom f) :=
  w104757 f _

theorem w328116 (f : R →+* S) (N : σ.w380327 → R[X][Y]) (c : σ.Γ) (d : ℕ) (q : R[X][Y]) :
    σ.w626054 (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) =
      (σ.w626054 N c d q).map (mapRingHom f) :=
  w944670 f d q _ _ _

theorem w894855 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y]) (c : σ.Γ) :
    σ.w673880 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.w673880 G N c).map (mapRingHom f) := by
  rw [w673880, w673880, derivative_map, w328116]

theorem w085392 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y]) (c : σ.Γ) :
    σ.w779542 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.w779542 G N c).map (mapRingHom f) :=
  w206193 f _ _ _

theorem w248413 (j : σ.w420227 → ι) (c : σ.Γ) : w818322 fun _ _ x => w399135 (fun l => x (j l)) c :=
  fun _ _ _ _ f x => w009146 f (fun l => x (j l)) c

theorem w378728 (j : σ.w420227 → ι) (c : σ.Γ) (s : σ.w380327) :
    w818322 fun _ _ x => w136368 (fun l => x (j l)) c s :=
  fun _ _ _ _ f x => w415323 f (fun l => x (j l)) c s

theorem w641383 {E : w244453 ι} {N : σ.w380327 → w244453 ι} (hN : ∀ s, w818322 (N s))
    (hE : w818322 E) (c : σ.Γ) (d : ℕ) : w818322 fun R _ x => σ.w626054 (fun s => N s R x) c d (E R x) :=
  w818322.w853463 hE (hN _) (hN _) (hN _) d

theorem w300038 {G : σ.Γ → w244453 ι} {N : σ.w380327 → w244453 ι} (hG : ∀ c, w818322 (G c))
    (hN : ∀ s, w818322 (N s)) (c : σ.Γ) :
    w818322 fun R _ x => σ.w673880 (fun c => G c R x) (fun s => N s R x) c :=
  w641383 hN (hG c).v367928 c _

theorem w924454 {G : σ.Γ → w244453 ι} {N : σ.w380327 → w244453 ι} (hG : ∀ c, w818322 (G c))
    (hN : ∀ s, w818322 (N s)) (c : σ.Γ) :
    w818322 fun R _ x => σ.w779542 (fun c => G c R x) (fun s => N s R x) c :=
  (hG _).w134753 (hN _) (hN _)

theorem w385011 (j : σ.w420227 → ι) : v556251 fun _ _ x => Core fun l => x (j l) := by
  have hG : ∀ c, w818322 fun _ _ x => w399135 (fun l => x (j l)) c := w248413 j
  have hN : ∀ s, w818322 fun _ _ x => w872776 (fun l => x (j l)) s := fun s => w378728 j _ s
  have hm : ∀ c (R : Type) [CommRing R] (x : ι → R), (w399135 (fun l => x (j l)) c).Monic :=
    fun c _ _ _ => w024196 _ c
  have w920755 := w300038 hG hN
  have hwr := w924454 hG hN
  have irred := v556251.forall' fun c => v556251.v715624 (fun a q => j (.irred c a q)) fun a =>
    ((hG c).w134753 (hG c).v367928 (w818322.w460232 _ a)).v439107 (hG c) (hm c)
  have unit := v556251.forall' fun c => v556251.v375454 (hG c)
    (((w378728 j c (σ.s c 0)).mul (w818322.w548488 fun q => j (.unit c q))).v121055
      ((hG c).v367928.pow (4 * σ.w095456 + 1))) (hm c)
  have nonzero := v556251.forall' fun c => v556251.v715624 (α := Unit) (fun _ q => j (.nonzero c q)) fun _ =>
    ((hN (σ.s c 0)).mul (w920755 c)).v439107 (hG σ.w827718) (hm σ.w827718)
  have w514982 := v556251.v375454 (hG σ.w827718)
    ((hN (σ.s σ.w827718 1)).v121055 (w818322.w822601.mul (hN (σ.s σ.w827718 0)))) (hm σ.w827718)
  have w983083 := v556251.v375454 (hG σ.w827718)
    ((hN (σ.s σ.w827718 2)).v121055 (w818322.w063560.mul (hN (σ.s σ.w827718 0)))) (hm σ.w827718)
  have eqn := v556251.forall' fun c =>
    v556251.v375454 (hG σ.w827718) (w641383 hN (hG c) c σ.w095456) (hm σ.w827718)
  have transition := v556251.forall' fun c => v556251.forall' fun s => v556251.v375454 (hG σ.w827718)
    (((hN s).mul ((((hN (σ.s c 0)).pow (σ.w095456 + 2)).mul ((w920755 c).pow σ.w095456)).pow (σ.wt s))).v121055
      ((w641383 hN (w378728 j c s) c (σ.wt s * σ.w095456 ^ 2)).mul
        (((hwr c).mul ((hG σ.w827718).v367928.pow (σ.w095456 - 1))).pow (σ.wt s))))
    (hm σ.w827718)
  have cover := v556251.forall' fun b => v556251.forall' fun i => v556251.v375454 (hG σ.w827718)
    (((hN (σ.s (σ.base b) i)).pow (4 * σ.w095456 + 1)).v121055 (w818322.v078602 Finset.univ fun b' _ =>
      (w641383 hN (w818322.w548488 fun q => j (.cover b i b' q)) (σ.base b')
        (3 * σ.w095456 + 1)).mul ((hN (σ.s (σ.base b') 0)).mul (w920755 (σ.base b')))))
    (hm σ.w827718)
  have inf := v556251.v375454 (hG σ.w827718) (((hN (σ.s (σ.base 1) 0)).pow 19).v121055
    (((hN (σ.inf 0)).mul ((hN (σ.s σ.w827718 0)).pow 9)).add
      ((hN (σ.inf 1)).mul (((hN (σ.s σ.w827718 0)).pow 8).mul
        ((hG σ.w827718).v367928.pow (4 * σ.w095456)))))) (hm σ.w827718)
  refine (irred.v873474 (unit.v873474 (nonzero.v873474 (w514982.v873474 (w983083.v873474 (eqn.v873474 (transition.v873474
    (cover.v873474 inf)))))))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩ => ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩,
    fun ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩ => ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩⟩

theorem w530695 {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.w380327) (j : σ.w420227 → ι)
    (l : α → v126896 d → ι) : v556251 fun _ _ x => v754733 (fun v => x (j v)) f fun a q => x (l a q) :=
  v556251.v715624 l fun a =>
    (w378728 j _ (f a)).v439107 (w248413 j _) fun _ _ _ => w024196 _ _

theorem Core.map {x : σ.w420227 → R} (h : Core x) (f : R →+* S) : Core fun l => f (x l) :=
  (w385011 (ι := σ.w420227) id).map f h

theorem v754733.map {α : Type} [DecidableEq α] {d : ℕ} {x : σ.w420227 → R} {e : α → σ.w380327}
    {L : α → v126896 d → R} (h : v754733 x e L) (f : R →+* S) :
    v754733 (fun l => f (x l)) e fun a q => f (L a q) :=
  (w530695 (ι := σ.w420227 ⊕ α × v126896 d) e Sum.inl fun a q => Sum.inr (a, q)).map f
    (x := Sum.elim x fun p => L p.1 p.2) h

end v088177

namespace w609803

variable {β : w609803 σ}

private theorem w434516 (y : β.w204133 → R) :
    (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
  simp only [← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt _

theorem w312038 (y : β.w204133 → R) : (w270279 y).Monic := by
  nontriviality R
  refine (monic_X_pow β.d).add_of_left ?_
  rw [degree_X_pow]
  exact w434516 y

theorem w291900 [Nontrivial R] (y : β.w204133 → R) : (w270279 y).natDegree = β.d := by
  rw [w270279, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact w434516 y

theorem w926879 (f : R →+* S) (y : β.w204133 → R) :
    w270279 (fun l => f (y l)) = (w270279 y).map f := by
  simp only [w270279, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, map_monomial]

theorem w653306 (j : β.w204133 → ι) : w818322 fun _ _ x => C (w270279 fun l => x (j l)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, w926879]

private theorem w451814 (j : β.w204133 → ι) (i : Fin β.r) :
    w818322 fun _ _ x => C (w270279 (fun l => x (j l)) - C (w527508 (fun l => x (j l)) i)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, Polynomial.map_sub, w926879, Polynomial.map_C]
  rfl

private theorem w123560 (j : β.w204133 → ι) :
    w818322 fun _ _ x => C (derivative (w270279 fun l => x (j l))) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, w926879, derivative_map]

theorem w026592 (j : σ.w420227 → ι) (j' : β.w204133 → ι) :
    v556251 fun _ _ x => v782116 (fun l => x (j' l)) fun l => x (j l) := by
  have hG := v088177.w248413 j σ.w827718
  have hN : ∀ s, w818322 fun _ _ x => v088177.w872776 (fun l => x (j l)) s := fun s => v088177.w378728 j _ s
  have hm : ∀ (R : Type) [CommRing R] (x : ι → R), (v088177.w197318 fun l => x (j l)).Monic :=
    fun _ _ _ => v088177.w024196 _ _
  have eta := v556251.v375454 hG (((w818322.v227210 Finset.univ fun i _ => w451814 j' i).mul
    ((hN (σ.s σ.w827718 0)).pow β.m)).v121055
    ((hN β.eta).mul ((w123560 j').mul (hG.v367928.pow σ.w095456)))) hm
  have factor := v556251.forall' fun i => v556251.forall' fun e => v556251.v375454 hG
    (((w451814 j' i).mul (hN (β.bot i e))).v121055 ((hN (β.top i e)).mul ((hN β.eta).pow (e.val + 1)))) hm
  have w096180 := v556251.forall' fun i => v556251.v375454 hG (((hN (σ.s σ.w827718 0)).pow β.M).v121055
    (((w451814 j' i).mul (hN (β.w610401 i))).add (w818322.v078602 Finset.univ fun e _ =>
      (hN (β.w129921 i e)).mul ((hN (β.top i e)).mul (hN (β.bot i e)))))) hm
  have inverse : v556251 fun _ _ x => ∀ a b : Fin β.r, a ≠ b →
      (w527508 (fun l => x (j' l)) a - w527508 (fun l => x (j' l)) b) * x (j' (.inverse a b)) = 1 := by
    refine v556251.forall' fun a => v556251.forall' fun b => ?_
    by_cases hab : a = b
    · exact (v556251.v912193 0 0).congr fun _ _ _ => by simp [hab]
    · refine (v556251.v912193 ((MvPolynomial.X (j' (.value a)) - MvPolynomial.X (j' (.value b))) *
        MvPolynomial.X (j' (.inverse a b))) 1).congr fun _ _ _ => ?_
      simp [hab, w527508]
  refine (eta.v873474 (factor.v873474 (w096180.v873474 inverse))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem v782116.map {x : σ.w420227 → R} {y : β.w204133 → R} (h : v782116 y x) (f : R →+* S) :
    v782116 (fun l => f (y l)) fun l => f (x l) :=
  (w026592 (ι := σ.w420227 ⊕ β.w204133) Sum.inl Sum.inr).map f (x := Sum.elim x y) h

end w609803

end w439130.w250134
