module
public import P.M97702
public import P.M33139

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem w391095 {R : Type} [CommRing R] [Algebra k R] (ξ w005195 : Fin (r + 1) → R)
    (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun m => inl (ξ m) + inr (w005195 m) : Fin (r + 1) → DualNumber R) p =
      inl (aeval ξ p) + inr (∑ n, aeval ξ (pderiv n p) * w005195 n) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq => rw [map_add, hp, hq]; ext <;> simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Derivation.leibniz, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, add_zero, zero_add,
        apply_ite (aeval ξ), map_zero, map_one, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul,
        zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
      rw [add_comm]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => by ring)

namespace w436414
variable {T : w424533 ρ} {t : ℕ} {E : w436414 T t}

private def w399094 {R : Type} [CommRing R] (w : R) : (DualNumber R)ˣ where
  val := inl 1 + inr w
  inv := inl 1 - inr w
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def w177166 (R : Type) [CommRing R] [Algebra k R] (w : R) : DualNumber k →ₐ[k] DualNumber R :=
  w732178.w520163 ((Algebra.ofId k R).comp (fstHom k k k)) (fun u => algebraMap k R u.snd * w)
    (fun a b => by simp [add_mul]) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

private theorem w971882 (R : Type) [CommRing R] [Algebra k R] (w : R) (u : DualNumber k) :
    w177166 R w u = inl (algebraMap k R u.fst) + inr (algebraMap k R u.snd * w) := rfl

private theorem w872689 (R : Type) [CommRing R] [Algebra k R] (w : R) :
    Units.map (w177166 (k := k) R w : DualNumber k →* DualNumber R) (w399094 (1 : k)) = w399094 w := by
  apply Units.ext
  ext <;> simp [w399094, w971882]

private theorem w265592 {R : Type} [CommRing R] [Algebra k R] (u : (DualNumber R)ˣ) :
    u / Units.map (((inlAlgHom k R R).comp (fstHom k R R) : DualNumber R →ₐ[k] DualNumber R) :
      DualNumber R →* DualNumber R) u =
      w399094 ((u : DualNumber R).snd * ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  apply Units.ext
  have hu : ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst * (u : DualNumber R).fst = 1 := by
    rw [← fst_mul, Units.inv_mul, fst_one]
  rw [div_eq_mul_inv, Units.val_mul, Units.coe_map_inv]
  ext
  · simp [w399094]; linear_combination hu
  · simp [w399094, mul_comm]

private theorem w475180 {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    w989286 (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [w989286]

namespace v601116
variable (D : E.v601116) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (w364015 r t + 1)) k}

private theorem w004313 {R : Type} [CommRing R] [Algebra k R] (b : Fin (r + 1))
    (x : {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}) (u : Fin t → Rˣ) :
    D.w588642 (D.sec b R x + E.w208618 (.ofMul u)) ((index r t).symm (b, b, none)) (D.v812463 b x.1 u) := by
  refine ⟨Or.inl (by simp [w131038]), ?_⟩
  have hidx : (index r t ((index r t).symm (b, b, none))).1 = b := by simp
  have key : ∀ (b' : Fin (r + 1)) (hb : b' = b) (h' : x.1 b' = 1 ∧ ∀ i, aeval x.1 (ρ i) = 0),
      D.sec b R x = D.sec b' R ⟨x.1, h'⟩ := by
    rintro _ rfl _; rfl
  have hat : T.w588642 (E.proj (D.sec b R x + E.w208618 (.ofMul u))) (index r t ((index r t).symm (b, b, none))).1 x.1 := by
    rw [hidx, map_add, (E.exact _).2 ⟨_, rfl⟩, add_zero]
    exact D.w807773 b R x
  refine ⟨x.1, u, hat, congrArg (· + _) (key _ hidx _), ?_⟩
  rw [hidx]

private theorem w937789 (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (m : Fin (w364015 r t + 1)) :
    D.v812463 b x 1 m = aeval x (X (index r t m).2.1 * D.H b (index r t m).1 (index r t m).2.2) := by
  simp [v812463, w475180]

private theorem w069173 (hT : ∀ j, T.w449565 j) (hV : D.w712523 ρ') (hC : D.v468098 ρ')
    {o : Fin (w364015 r t + 1)} {e : Fin (w364015 r t + 1) → k}
    (h0 : (D.group hT hV hC).w588642 (0 : E.w300491 k) o e) (j : Fin t) :
    ∃ κ : Fin (w364015 r t + 1) → k, (D.group hT hV hC).w588642
      (E.w208618 (.ofMul (Pi.mulSingle j (w399094 (1 : k))))) o fun a => inl (e a) + inr (κ a) := by
  set G := D.group hT hV hC
  have h1 : (fun i => Units.map (fstHom k k k : DualNumber k →* k) ((Pi.mulSingle j (w399094 (1 : k)) : Fin t → (DualNumber k)ˣ) i)) = 1 := by
    funext i
    by_cases hij : i = j
    · subst hij; apply Units.ext; simp [w399094]
    · simp [Pi.mulSingle_apply, hij]
  have hz : E.map (fstHom k k k) (E.w208618 (.ofMul (Pi.mulSingle j (w399094 (1 : k))))) = 0 := by
    rw [E.w365817, h1, ofMul_one, map_zero]
  have w918091 : G.w588642 (G.map (fstHom k k k) (E.w208618 (.ofMul (Pi.mulSingle j (w399094 (1 : k)))))) o e := by
    change G.w588642 (E.map (fstHom k k k) _) o e
    rw [hz]; exact h0
  obtain ⟨y, hy⟩ := w732178.w534371 G (fstHom k k k) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => w732178.w247241 hs) _ ⟨e, w918091⟩
  have hfst := w732178.w481810 G (G.w787525 (fstHom k k k) hy) w918091
  refine ⟨fun a => (y a).snd, w732178.w581839 G hy (funext fun a => ?_)⟩
  have := congrFun hfst a
  ext <;> simp_all

private theorem w259004 (hT : ∀ j, T.w449565 j) (hV : D.w712523 ρ') (hC : D.v468098 ρ')
    {o : Fin (w364015 r t + 1)} {e : Fin (w364015 r t + 1) → k}
    (h0 : (D.group hT hV hC).w588642 (0 : E.w300491 k) o e) {κ : Fin t → Fin (w364015 r t + 1) → k}
    (hκ : ∀ j, (D.group hT hV hC).w588642 (E.w208618 (.ofMul (Pi.mulSingle j (w399094 (1 : k))))) o
      fun a => inl (e a) + inr (κ j a))
    {R : Type} [CommRing R] [Algebra k R] (w : Fin t → R) :
    (D.group hT hV hC).w588642 (E.w208618 (.ofMul fun i => w399094 (w i))) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j, algebraMap k R (κ j a) * w j) := by
  set G := D.group hT hV hC
  have ht := w732178.w213176 G h0
  have key : ∀ s : Finset (Fin t), G.w588642 (E.w208618 (.ofMul fun i => if i ∈ s then w399094 (w i) else 1)) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j ∈ s, algebraMap k R (κ j a) * w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false, Finset.sum_empty]
      rw [show (Additive.ofMul fun _ : Fin t => (1 : (DualNumber R)ˣ)) = 0 from ofMul_one, map_zero]
      exact w732178.w581839 G (w732178.w141892 G h0 _) (funext fun a => by ext <;> simp [algebraMap_eq_inl'])
    | insert j s hj ih =>
      have hsplit : (fun i => if i ∈ insert j s then w399094 (w i) else 1) =
          (fun i => if i ∈ s then w399094 (w i) else 1) *
            fun i => Units.map (w177166 (k := k) R (w j) : DualNumber k →* DualNumber R) ((Pi.mulSingle j (w399094 (1 : k)) : Fin t → (DualNumber k)ˣ) i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj, w872689]
        · simp [hij, Pi.mulSingle_apply]
      rw [hsplit, ofMul_mul, map_add, ← E.w365817]
      have h2 := w732178.w581839 G (G.w787525 (w177166 (k := k) R (w j)) (hκ j))
        (funext fun a => by simp [w971882] :
          (fun a => w177166  (k := k) R (w j) (inl (e a) + inr (κ j a))) =
            fun a => inl (algebraMap k R (e a)) + inr (algebraMap k R (κ j a) * w j))
      exact w732178.w581839 G (ht R _ _ _ _ ih h2) (funext fun a => by rw [Finset.sum_insert hj, add_comm (algebraMap k R (κ j a) * w j)])
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this

theorem w926447 (hT : ∀ j, T.w449565 j) (hV : D.w712523 ρ') (hC : D.v468098 ρ') {o : Fin (w364015 r t + 1)}
    {e : Fin (w364015 r t + 1) → k} (h0 : (D.group hT hV hC).w588642 (0 : E.w300491 k) o e)
    {c : Fin (w364015 r t + 1) → Fin (w364015 r t + 1) → Fin (w364015 r t + 1) →
      MvPolynomial (Fin (w364015 r t + 1)) k}
    (w248070 : (D.group hT hV hC).w565239 o e c) (a : Fin (w364015 r t + 1)) (l : Fin (r + 1)) :
    ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      ∀ (R : Type) [CommRing R] [Algebra k R] (ξ w005195 : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
        ξ l = 1 → w005195 l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (w005195 m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
        ∑ m, aeval (fun m => (D.v812463 l (fun m => inl (ξ m) + inr (w005195 m)) U m).fst)
            (c a ((index r t).symm (l, l, none)) m) * (D.v812463 l (fun m => inl (ξ m) + inr (w005195 m)) U m).snd =
          ∑ m, aeval ξ (P m) * w005195 m +
            ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  choose κ hκ using fun j => w069173 D hT hV hC h0 j
  set G := D.group hT hV hC
  set c0 := (index r t).symm (l, l, none)
  set Y : Fin (w364015 r t + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun m => X (index r t m).2.1 * D.H l (index r t m).1 (index r t m).2.2 with hY
  refine ⟨fun n => ∑ m, bind₁ Y (c a c0 m) * pderiv n (Y m), fun j => κ j a, ?_⟩
  intro R _ _ ξ w005195 U hl hl' hρ
  set w868890 : Fin (r + 1) → DualNumber R := fun m => inl (ξ m) + inr (w005195 m) with w556239
  have hxd : w868890 l = 1 ∧ ∀ i, aeval w868890 (ρ i) = 0 := ⟨by simp [w868890, hl, hl'], hρ⟩
  let π : DualNumber R →ₐ[k] DualNumber R := (inlAlgHom k R R).comp (fstHom k R R)
  have hπ : ∀ v, π v = inl v.fst := fun v => rfl
  have w495259 : ∀ u : Fin t → (DualNumber R)ˣ, G.w588642 (D.sec l _ ⟨w868890, hxd⟩ + E.w208618 (.ofMul u) -
      E.map π (D.sec l _ ⟨w868890, hxd⟩ + E.w208618 (.ofMul u))) o fun a => inl (algebraMap k R (e a)) +
        inr (∑ m, aeval (fun m => (D.v812463 l w868890 u m).fst) (c a c0 m) * (D.v812463 l w868890 u m).snd) := by
    intro u
    have hP := w004313 D l ⟨w868890, hxd⟩ u
    refine w248070 R c0 _ _ _ _ (w732178.w581839 G hP (funext fun m => (inl_fst_add_inr_snd_eq _).symm)) ?_
    exact w732178.w581839 G (G.w787525 π hP) (funext fun m => hπ _)
  have h1 := w495259 U
  have hS := w495259 1
  rw [ofMul_one, map_zero, add_zero] at hS
  have hB : G.w588642 (E.w208618 (.ofMul U) - E.map π (E.w208618 (.ofMul U))) o fun a => inl (algebraMap k R (e a)) +
      inr (∑ j, algebraMap k R (κ j a) *
        ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
    have hU : E.w208618 (.ofMul U) - E.map π (E.w208618 (.ofMul U)) = E.w208618 (.ofMul fun i =>
        w399094 ((U i : DualNumber R).snd * (((U i)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
      rw [E.w365817, ← map_sub, ← ofMul_div]
      congr 1
      congr 1
      funext i
      rw [Pi.div_apply]
      exact w265592 (U i)
    rw [hU]
    exact w259004 D hT hV hC h0 hκ _
  have hsum := w732178.w213176 G h0 R _ _ _ _ hS hB
  have heq : D.sec l _ ⟨w868890, hxd⟩ + E.w208618 (.ofMul U) - E.map π (D.sec l _ ⟨w868890, hxd⟩ + E.w208618 (.ofMul U)) =
      (D.sec l _ ⟨w868890, hxd⟩ - E.map π (D.sec l _ ⟨w868890, hxd⟩)) +
        (E.w208618 (.ofMul U) - E.map π (E.w208618 (.ofMul U))) := by
    rw [map_add]; abel
  have h2 := congrArg TrivSqZeroExt.snd
    (congrFun (w732178.w481810 G h1 ((congrArg (fun P => G.w588642 P o _) heq).mpr hsum)) a)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h2
  rw [h2]
  congr 1
  have hc : ∀ m, D.v812463 l w868890 1 m = inl (aeval ξ (Y m)) + inr (∑ n, aeval ξ (pderiv n (Y m)) * w005195 n) :=
    fun m => by rw [w937789, w391095]
  have hb : ∀ p, aeval (fun m => aeval ξ (Y m)) p = aeval ξ (bind₁ Y p) := fun p => (aeval_bind₁ _ _ _).symm
  simp only [hc, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, hb]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end v601116
end w436414
end w387988.w430892
