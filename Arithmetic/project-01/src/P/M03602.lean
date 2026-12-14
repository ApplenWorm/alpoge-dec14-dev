module
public import P.M44104
public import P.M24331

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

abbrev w310290 := List (List ℕ × ℤ)

namespace w310290

def v324270 (n : ℕ) (c : w310290) : MvPolynomial (Fin n) ℤ :=
  (c.map fun t => C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0).sum

def add (p q : w310290) : w310290 := p ++ q

def v480196 (p : w310290) : w310290 := p.map fun t => (t.1, -t.2)

def v121055 (p q : w310290) : w310290 := add p (v480196 q)

def w411129 (e f : List ℕ) : List ℕ :=
  (List.range (max e.length f.length)).map fun i => e.getD i 0 + f.getD i 0

def mul (p q : w310290) : w310290 :=
  p.flatMap fun s => q.map fun t => (w411129 s.1 t.1, s.2 * t.2)

def const (a : ℤ) : w310290 := [([], a)]

def pow (p : w310290) : ℕ → w310290
  | 0 => const 1
  | k + 1 => mul p (pow p k)

def v910903 (i : ℕ) : w310290 := [(List.replicate i 0 ++ [1], 1)]

def v282541 (i : ℕ) (p : w310290) : w310290 :=
  p.map fun t => ((List.range (max t.1.length (i + 1))).map
    (fun j => if j = i then t.1.getD j 0 - 1 else t.1.getD j 0), t.2 * (t.1.getD i 0 : ℤ))

def trunc (n : ℕ) (p : w310290) : w310290 := p.map fun t => (t.1.take n, t.2)

def w004896 (l : List (w310290 × w310290)) : w310290 :=
  (l.map fun x => mul x.1 x.2).foldr add []

def v423472 (lam : List ℤ) : w310290 :=
  (List.range lam.length).map fun i => (List.replicate i 0 ++ [1], lam.getD i 0)

def w352812 (n : ℕ) (lam : List ℤ) (p : w310290) : w310290 :=
  p.flatMap fun t => mul [(t.1.take n, t.2)] (pow (v423472 lam) (t.1.getD n 0))

def w112503 (n : ℕ) (p : w310290) (e : List ℕ) : ℤ :=
  ((p.filter fun t => (List.range n).all fun i => t.1.getD i 0 == e.getD i 0).map
    Prod.snd).sum

def w437927 (n : ℕ) (p q : w310290) : Bool :=
  (p ++ q).all fun t => w112503 n p t.1 == w112503 n q t.1

def w045376 (n : ℕ) (ok : ℕ → Bool) (p : w310290) : Bool :=
  p.all fun t => (List.range n).all fun i => ok i || t.1.getD i 0 == 0

def size (n : ℕ) (p : w310290) : ℕ :=
  (p.map fun t => ((t.1.take n).sum + t.2.natAbs)).sum

end w310290

structure w374183 where
  w192970 : List ℤ
  others : List ℕ
  degree : ℕ
  leading : w310290
  remainder : w310290
  denominator : w310290
  w686176 : List w310290
  delta : w310290
  discriminant : w310290
  w096180 : w310290 × w310290
  w000383 : w310290 × w310290 × w310290 × w310290
  membership : List (List w310290)
  w192345 : ℕ
  cover : List (List w310290 × List w310290)

abbrev w192211 :=
  List ℤ × List ℕ × ℕ × w310290 × w310290 × w310290 × List w310290 × w310290 × w310290 ×
    (w310290 × w310290) × (w310290 × w310290 × w310290 × w310290) × List (List w310290) ×
      ℕ × List (List w310290 × List w310290)

def w374183.w286634 : w374183 ≃ w192211 where
  toFun s := (s.w192970, s.others, s.degree, s.leading, s.remainder, s.denominator,
    s.w686176, s.delta, s.discriminant, s.w096180, s.w000383, s.membership, s.w192345,
    s.cover)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable w374183 := Primcodable.ofEquiv _ w374183.w286634

instance : Inhabited w374183 :=
  ⟨⟨[], [], 0, [], [], [], [], [], [], ([], []), ([], [], [], []), [], 0, []⟩⟩

namespace w374183

variable (n : ℕ) (s : w374183)

open w310290

def w381559 : w310290 :=
  add (mul s.leading (pow (v910903 n) s.degree)) s.remainder

def equations : List w310290 :=
  s.w381559 n :: (s.others.zip s.w686176).map fun x => v121055 (mul s.denominator (v910903 x.1)) x.2

def w983068 (i : ℕ) : Bool := i != n && !(s.others.contains i)

def check (ρ : List w310290) (w436464 : List w310290) : Bool :=
  let m := n + 1
  let G := s.w381559 n
  let w228561 := s.equations n
  let w036638 := fun i => s.w983068 n i || i == n
  s.w192970.length == n && s.others.Nodup && s.others.all (· < n) && 0 < s.degree &&
    s.w686176.length == s.others.length &&
    w045376 m (s.w983068 n) s.leading && w045376 m w036638 s.remainder &&
    s.remainder.all (fun t => t.1.getD n 0 < s.degree) &&
    w045376 m (s.w983068 n) s.denominator && s.w686176.all (w045376 m w036638) &&
    w045376 m (s.w983068 n) s.discriminant &&
    w437927 m (add (mul s.w096180.1 G) (mul s.w096180.2 (v282541 n G))) s.discriminant &&
    w437927 m (mul s.leading s.w000383.1) s.delta &&
    w437927 m (mul s.denominator s.w000383.2.1) s.delta &&
    w437927 m (mul s.discriminant s.w000383.2.2.1) s.delta &&
    w437927 m (mul (mul (v282541 n G) (pow s.denominator s.others.length)) s.w000383.2.2.2) s.delta &&
    s.membership.length == ρ.length &&
    ((ρ.map (trunc n)).zip s.membership).all (fun x => x.2.length == w228561.length &&
      w437927 m (mul s.delta x.1) (w004896 (x.2.zip w228561))) &&
    s.cover.length == w228561.length &&
    (w228561.zip s.cover).all (fun x => x.2.1.length == ρ.length && x.2.2.length == w436464.length &&
      w437927 n (mul (pow (w352812 n s.w192970 s.delta) s.w192345)
              (pow (w352812 n s.w192970 x.1) s.w192345))
        (add (w004896 (x.2.1.zip ρ)) (w004896 (x.2.2.zip w436464))))

def w478615 : w310290 := w352812 n s.w192970 s.delta

def size : ℕ :=
  n + 1 + (s.w192970.map Int.natAbs).sum + ((s.delta :: s.equations n).map (w310290.size (n + 1))).sum

end w374183

abbrev w364740 := List w374183 × List w310290 × List w310290 × ℤ

def w683990 (n : ℕ) (ρ : List w310290) (c : w364740) : Bool :=
  let w746212 := c.1.map (w374183.w478615 n)
  c.2.2.2 != 0 && c.2.1.length == ρ.length && c.2.2.1.length == c.1.length &&
    w310290.w437927 n (w310290.add (w310290.w004896 (c.2.1.zip ρ))
      (w310290.w004896 (c.2.2.1.zip w746212))) (w310290.const c.2.2.2) &&
    (List.range c.1.length).all fun t =>
      ((c.1.getD t default).check n ρ (w746212.take t))

def w642404 (n : ℕ) (c : w364740) : ℕ := (c.1.map (w374183.size n)).sum + n + 1

def w781135 : Prop :=
  ∀ (n : ℕ) (ρ : List w310290) (c : w364740), w683990 n ρ c = true →
    ∃ (V : Fin c.1.length → v897773 (Fin (n + 1))) (lam : Fin c.1.length → Fin n → ℤ),
      (∀ t, (V t).v967289 ∧ (V t).w016848 (w642404 n c) ∧ ∀ l, |lam t l| ≤ w642404 n c) ∧
      (∀ t (j : Fin ρ.length), (V t).Δ * rename Fin.castSucc ((ρ.get j).v324270 n) ∈
        Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin n → K),
        (∀ j : Fin ρ.length, aeval x ((ρ.get j).v324270 n) = 0) →
        ∃ t, (∀ i, aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) ((V t).eqn i) = 0) ∧
          aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) (V t).Δ ≠ 0

def w327527 : Prop :=
  ∀ (n : ℕ) (ρ : List w310290), ∃ c : w364740, w683990 n ρ c = true

def w881590 : Prop :=
  Computable (fun x : ℕ × List w310290 × w364740 => w683990 x.1 x.2.1 x.2.2) ∧
    Computable (fun x : ℕ × w364740 => w642404 x.1 x.2)


def w868571 : Prop :=
  (∀ (n : ℕ) (p q : w310290), (w310290.add p q).v324270 n = p.v324270 n + q.v324270 n) ∧
  (∀ (n : ℕ) (p q : w310290), (w310290.v121055 p q).v324270 n = p.v324270 n - q.v324270 n) ∧
  (∀ (n : ℕ) (p q : w310290), (w310290.mul p q).v324270 n = p.v324270 n * q.v324270 n) ∧
  (∀ (n : ℕ) (p : w310290) (k : ℕ), (w310290.pow p k).v324270 n = p.v324270 n ^ k) ∧
  (∀ (n : ℕ) (a : ℤ), (w310290.const a).v324270 n = C a) ∧
  (∀ (n i : ℕ) (hi : i < n), (w310290.v910903 i).v324270 n = X ⟨i, hi⟩) ∧
  (∀ (n i : ℕ) (hi : i < n) (p : w310290),
    (w310290.v282541 i p).v324270 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.v324270 n)) ∧
  (∀ (n : ℕ) (lam : List ℤ) (p : w310290), lam.length = n →
    (w310290.w352812 n lam p).v324270 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.v324270 (n + 1))) ∧
  (∀ (n : ℕ) (p : w310290), (w310290.trunc n p).v324270 (n + 1) = rename Fin.castSucc (p.v324270 n)) ∧
  (∀ (n : ℕ) (l : List (w310290 × w310290)),
    (w310290.w004896 l).v324270 n = (l.map fun x => x.1.v324270 n * x.2.v324270 n).sum) ∧
  (∀ (n : ℕ) (p q : w310290), w310290.w437927 n p q = true ↔ p.v324270 n = q.v324270 n) ∧
  (∀ (n : ℕ) (ok : ℕ → Bool) (p : w310290), w310290.w045376 n ok p = true →
    ∀ v ∈ (p.v324270 n).vars, ok v = true) ∧
  (∀ (n : ℕ) (p : w310290), (p.v324270 n).totalDegree ≤ w310290.size n p ∧
    ∀ a, |(p.v324270 n).coeff a| ≤ w310290.size n p) ∧
  (∀ (n : ℕ) (i : Fin n) (d : ℕ) (p : w310290), 0 < d → (∀ t ∈ p, t.1.getD i 0 < d) →
    (p.v324270 n).degreeOf i < d)

def w426269 : Prop := w868571 → w781135

def w669227 : Prop :=
  Computable₂ w310290.add ∧ Computable w310290.v480196 ∧ Computable₂ w310290.mul ∧
  Computable₂ w310290.pow ∧ Computable w310290.const ∧ Computable w310290.v910903 ∧
  Computable₂ w310290.v282541 ∧ Computable₂ w310290.trunc ∧ Computable w310290.w004896 ∧
  Computable (fun x : ℕ × List ℤ × w310290 => w310290.w352812 x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × w310290 × w310290 => w310290.w437927 x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × List ℕ × w310290 =>
    w310290.w045376 x.1 (fun i => !(x.2.1.contains i)) x.2.2) ∧
  Computable₂ w310290.size

def w268740 : Prop := w669227 → w881590

def w485539 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    w299498 ρ s →
    ∃ (V : Fin (m s) → v897773 (Option ι)) (c : Fin (m s) → ι → ℤ),
      (∀ t, (V t).v967289 ∧ (V t).w016848 (s' s) ∧ ∀ l, |c t l| ≤ s' s) ∧
      (∀ t j, (V t).Δ * rename some (ρ j) ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x)
            ((V t).eqn i) = 0) ∧
          aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x) (V t).Δ ≠ 0

def w950671 : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ w485539 m s'

def w657719 : Prop :=
  w781135 → w327527 → w881590 → w950671

def w649690 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N k n : ℕ), w299498 ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, w439130.v023688 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 8) →
      (∀ j, eval z (ρ j) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z D ∣ M →
      w439130.v023688 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : w357961.w560388.w846893.v129527 (w357961.w080701.w702044 p) (fun _ : ι => 2),
          P ∈ w357961.w560388.w846893.w271546 p _ _ 1 k ∧
          R ∈ w357961.w560388.w846893.w271546 p _ _ 1 k ∧
          P ∈ w357961.w560388.w846893.w271546 p _ _ τ γ ∧
          w357961.w560388.w846893.ev (w357961.w080701.w702044 p) _
            (w357961.w560388.w846893.w664217 p (w357961.w080701.w702044 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (w357961.w080701.w702044 p) S]
            (x : w357961.w560388.w846893.w300491 p ι S),
            (∀ j, aeval x (ρ j) = 0) → IsUnit ((aeval x D).coeff 0) →
            w357961.w560388.w846893.ev (w357961.w080701.w702044 p) _ x P =
              w357961.w560388.w846893.ev (w357961.w080701.w702044 p) _ x
                (w357961.w560388.w846893.w199037 p _ _ (X u) * R)) →
      w439130.v023688 (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def w400498 : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ w649690 J₀

def w266887 : Prop :=
  w638079 → w950671 → w400498

end w439130.w611278
