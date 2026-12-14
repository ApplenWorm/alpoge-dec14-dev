module
public import P.M89142

@[expose] public section

noncomputable section
namespace w387988.w430892.w732178
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : w424533 ρ)

def w520163 {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (δ : A → R)
    (w081924 : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = g a * δ b + g b * δ a)
    (hc : ∀ c : k, δ (algebraMap k A c) = 0) : A →ₐ[k] DualNumber R where
  toFun a := inl (g a) + inr (δ a)
  map_one' := by
    have := hc 1
    rw [map_one] at this
    ext <;> simp [this]
  map_mul' a b := by ext <;> simp [hmul] <;> ring
  map_zero' := by
    have h0 : δ 0 = 0 := by simpa using w081924 0 0
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [w081924]
  commutes' c := by ext <;> simp [hc, algebraMap_eq_inl']

theorem w633054 {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R)
    (δ : A → R) (w081924 hmul hc) (a : A) : w520163 g δ w081924 hmul hc a = inl (g a) + inr (δ a) := rfl

def w965472 {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) : L →ₐ[k] DualNumber L :=
  w520163 (AlgHom.id k L) D (fun a b => D.map_add a b)
    (fun a b => by simp [D.leibniz, smul_eq_mul]) (fun c => D.map_algebraMap c)

theorem w198585 {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) (t : L) :
    w965472 D t = inl t + inr (D t) := rfl

theorem w481810 {R : Type} [CommRing R] [Algebra k R] {P : T.w300491 R} {j} {x y : Fin (r + 1) → R}
    (hx : T.w588642 P j x) (hy : T.w588642 P j y) : x = y := by
  have h := T.w928753 hx hy
  rwa [(T.w400288 hx).1, one_smul] at h

theorem w581839 {R : Type} [CommRing R] [Algebra k R] {P : T.w300491 R} {j} {x y : Fin (r + 1) → R}
    (hx : T.w588642 P j x) (h : x = y) : T.w588642 P j y := h ▸ hx

theorem w141892 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.w588642 (0 : T.w300491 k) o e) (R : Type) [CommRing R]
    [Algebra k R] : T.w588642 (0 : T.w300491 R) o fun l => algebraMap k R (e l) := by
  have h := T.w787525 (Algebra.ofId k R) h0
  rwa [map_zero] at h

theorem w666783 {R : Type} [CommRing R] [Algebra k R] {P Q : T.w300491 R} {j} {x y : Fin (r + 1) → R}
    (hx : T.w588642 P j x) (hy : T.w588642 Q j y) (h : x = y) : P = Q := T.ext hx (h ▸ hy)

theorem w370866 {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (g : R →ₐ[k] U) (h : ∀ u, f' (f u) = g u) (P : T.w300491 R) :
    T.map f' (T.map f P) = T.map g P := by
  rw [T.map_map]; have : f'.comp f = g := AlgHom.ext h
  rw [this]

theorem w534371 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (π : S →ₐ[k] R)
    (hπ : Function.Surjective π) (hnil : ∀ s, π s = 0 → IsNilpotent s) (P : T.w300491 S) {j}
    (h : ∃ y, T.w588642 (T.map π P) j y) : ∃ y, T.w588642 P j y := by
  obtain ⟨I, hI⟩ := T.isOpen P j
  have h1 : I.map π = ⊤ := (hI R π).1 h
  obtain ⟨a, ha, w350689⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 (h1 ▸ Submodule.mem_top : (1 : R) ∈ I.map π)
  have hn : IsNilpotent (a - 1) := hnil _ (by simp [w350689])
  have hu : IsUnit a := by simpa using hn.isUnit_one_add
  have hI' : I = ⊤ := Ideal.eq_top_of_isUnit_mem I ha hu
  obtain ⟨y, hy⟩ := (hI S (AlgHom.id k S)).2 (by simp [hI'])
  exact ⟨y, by rwa [T.map_id] at hy⟩

theorem w247241 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] {s : TrivSqZeroExt R M} (h : s.fst = 0) : IsNilpotent s :=
  ⟨2, by ext <;> simp [pow_two, h]⟩

theorem w902530 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (x : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) : aeval (fun i => φ (x i)) p = φ (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

def w542889 (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber (DualNumber R) :=
  w520163 ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => inl u.snd) (fun a b => by simp)
    (fun a b => by ext <;> simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem w279527 (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    w542889 (k := k) R u = inl (inl u.fst) + inr (inl u.snd) := rfl

def swap (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber (DualNumber R) :=
  w520163 (w520163 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
      (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl']))
    (fun s => inl s.fst.snd + inr s.snd.snd) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [w633054] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

theorem v478785 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    swap (k := k) R s = inl (inl s.fst.fst + inr s.snd.fst) + inr (inl s.fst.snd + inr s.snd.snd) := rfl

def w385106 (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber R :=
  w520163 (fstHom k R R) (fun u => -u.snd) (fun a b => by simp; ring) (fun a b => by simp; ring)
    (fun c => by simp [algebraMap_eq_inl'])

theorem w095415 (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    w385106 (k := k) R u = inl u.fst + inr (-u.snd) := rfl

theorem w990043 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.w588642 (0 : T.w300491 k) o e) (ht : T.w764349 o e)
    {R : Type} [CommRing R] [Algebra k R] {m m' : Fin (r + 1) → R} {P Q : T.w300491 (DualNumber R)}
    (hP : T.w588642 P o fun a => inl (algebraMap k R (e a)) + inr (m a))
    (hQ : T.w588642 Q o fun a => inl (algebraMap k R (e a)) + inr (m' a)) :
    T.w588642 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (m a - m' a) := by
  have hN : T.w588642 (T.map (w385106 R) Q) o fun a => inl (algebraMap k R (e a)) + inr (-m' a) :=
    w581839 T (T.w787525 _ hQ) (by funext a; simp [w095415])
  have hz : Q + T.map (w385106 R) Q = 0 :=
    w666783 T (ht R m' (fun a => -m' a) Q _ hQ hN) (w141892 T h0 _) (by funext a; ext <;> simp [algebraMap_eq_inl'])
  have h := ht R m (fun a => -m' a) P _ hP hN
  rw [← neg_eq_of_add_eq_zero_right hz, ← sub_eq_add_neg] at h
  exact w581839 T h (by funext a; simp [sub_eq_add_neg])

theorem w235101 {R : Type} [CommRing R] [Algebra k R] {P : T.w300491 R} {j} {x : Fin (r + 1) → R}
    (hP : T.w588642 P j x) (hj : ¬T.w449565 j) (Q : T.w300491 R) (i) (y : Fin (r + 1) → R) : T.w588642 Q i y := by
  have : Subsingleton R := not_nontrivial_iff_subsingleton.mp fun h => hj (T.w400542 hP)
  obtain ⟨I, hI⟩ := T.isOpen Q i
  obtain ⟨z, hz⟩ := (hI R (AlgHom.id k R)).2 (Subsingleton.elim _ _)
  rw [T.map_id] at hz
  exact w581839 T hz (Subsingleton.elim _ _)

end w387988.w430892.w732178
