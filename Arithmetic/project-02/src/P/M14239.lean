module
public import P.M83181
public import P.M56525
public import P.M66300

@[expose] public section

noncomputable section

namespace w439130.w250134

variable {R : Type} [CommRing R] (ν : v100803 R) {s : w119141} {ψ φ : Type}

structure w390194.w841495 {κ : Type} (L : w390194 κ R) (n : ℕ) : Prop where
  w399135 : ν.w284285.size L.G ≤ n
  poly : ν.v185148.size L.π ≤ n
  centre : ν.size L.b ≤ n
  radius : ν.size L.ρ ≤ n
  w774887 : ν.size L.w609053 ≤ n
  denom : ν.v185148.size L.D ≤ n
  num : ∀ c, ν.w284285.size (L.num c) ≤ n
  weight : ∀ c, L.wt c ≤ n

structure w130153.w841495 {κ : Type} {N : ℕ} (t : w130153 κ N R) (n : ℕ) : Prop where
  eqn : ∀ c, ν.w284285.size (t.χ c) ≤ n
  trace : ∀ γ, ν.v185148.size (t.τ γ) ≤ n

structure w201712.w841495 (t : w201712 s R) (n : ℕ) : Prop where
  core : ∀ l, ν.size (t.core l) ≤ n
  branch : ∀ l, ν.size (t.branch l) ≤ n
  left : ∀ k a c, ν.size (t.left k a c) ≤ n
  U : ν.size t.U ≤ n
  w622650 : ν.size t.w622650 ≤ n
  q : ν.size t.q ≤ n
  w389306 : ν.size t.w389306 ≤ n
  w810337 : ∀ η, ν.w284285.size (t.w810337 η) ≤ n
  denom : ∀ η, ν.v185148.size (t.denom η) ≤ n
  w647359 : ∀ η, ν.v185148.size (t.w647359 η) ≤ n
  w144115 : ∀ η, t.w144115 η ≤ n

structure w950109.w841495 (t : w950109 s φ R) (n : ℕ) : Prop where
  scale : ∀ f c, ν.size (t.scale f c) ≤ n
  table : ∀ f η, (t.table f η).w841495 ν n

structure w001041.w841495 (P : w001041 R) (n : ℕ) : Prop where
  num : ν.w284285.size P.num ≤ n
  den : ν.w284285.size P.den ≤ n
  w826713 : ν.w284285.size P.w826713 ≤ n
  w294514 : ν.w284285.size P.w294514 ≤ n
  poly : ν.v185148.size P.n ≤ n
  w517729 : ν.v185148.size P.w517729 ≤ n
  w144115 : P.w144115 ≤ n
  inverse : ν.v185148.size P.a ≤ n
  eqn : ν.w284285.size P.χ ≤ n
  lcInv : ν.size P.lcInv ≤ n

structure w189896.w841495 (t : w189896 s φ R) (n : ℕ) : Prop where
  base : t.base.w841495 ν n
  classes : t.classes.w841495 ν n
  quotient : ∀ f a, ν.size (t.θ f a) ≤ n
  matrix : ∀ f a, ν.size (t.M f a) ≤ n

structure w577912.w841495 (t : w577912 s ψ φ R) (n : ℕ) : Prop where
  base : t.base.w841495 ν n
  classes : t.classes.w841495 ν n
  pair : ∀ f, (t.pair f).w841495 ν n
  part : ∀ f k l, ν.size (t.part f k l) ≤ n
  w633405 : ∀ f k l, ν.size (t.w633405 f k l) ≤ n

variable {ν} {m n : ℕ}

theorem w390194.w841495.mono {κ : Type} {L : w390194 κ R} (h : L.w841495 ν m) (hm : m ≤ n) : L.w841495 ν n :=
  ⟨h.w399135.trans hm, h.poly.trans hm, h.centre.trans hm, h.radius.trans hm, h.w774887.trans hm,
    h.denom.trans hm, fun c => (h.num c).trans hm, fun c => (h.weight c).trans hm⟩

theorem w130153.w841495.mono {κ : Type} {N : ℕ} {t : w130153 κ N R} (h : t.w841495 ν m) (hm : m ≤ n) :
    t.w841495 ν n :=
  ⟨fun c => (h.eqn c).trans hm, fun γ => (h.trace γ).trans hm⟩

theorem w201712.w841495.mono {t : w201712 s R} (h : t.w841495 ν m) (hm : m ≤ n) : t.w841495 ν n :=
  ⟨fun l => (h.core l).trans hm, fun l => (h.branch l).trans hm, fun k a c => (h.left k a c).trans hm,
    h.U.trans hm, h.w622650.trans hm, h.q.trans hm, h.w389306.trans hm, fun η => (h.w810337 η).trans hm,
    fun η => (h.denom η).trans hm, fun η => (h.w647359 η).trans hm, fun η => (h.w144115 η).trans hm⟩

theorem w950109.w841495.mono {t : w950109 s φ R} (h : t.w841495 ν m) (hm : m ≤ n) : t.w841495 ν n :=
  ⟨fun f c => (h.scale f c).trans hm, fun f η => (h.table f η).mono hm⟩

theorem w001041.w841495.mono {P : w001041 R} (h : P.w841495 ν m) (hm : m ≤ n) : P.w841495 ν n :=
  ⟨h.num.trans hm, h.den.trans hm, h.w826713.trans hm, h.w294514.trans hm, h.poly.trans hm,
    h.w517729.trans hm, h.w144115.trans hm, h.inverse.trans hm, h.eqn.trans hm, h.lcInv.trans hm⟩

theorem w189896.w841495.mono {t : w189896 s φ R} (h : t.w841495 ν m) (hm : m ≤ n) : t.w841495 ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f a => (h.quotient f a).trans hm, fun f a => (h.matrix f a).trans hm⟩

theorem w577912.w841495.mono {t : w577912 s ψ φ R} (h : t.w841495 ν m) (hm : m ≤ n) : t.w841495 ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f => (h.pair f).mono hm, fun f k l => (h.part f k l).trans hm,
    fun f k l => (h.w633405 f k l).trans hm⟩

end w439130.w250134
