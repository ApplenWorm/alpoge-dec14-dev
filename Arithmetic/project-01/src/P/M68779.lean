import P.M86950
import P.M67169
import P.M15703

set_option autoImplicit false
namespace w858682.w105255
open MvPolynomial w955610 E291425 Matrix w740347 w456828 w456828.C.w193593 w439130.V.w618655 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] w456828.w731930
variable {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {y : τ → L} {w : κ → L}

theorem v594492 {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := w161764 (w938509 h) e le_rfl
theorem w182240 {σ F : Type} [CommRing F] {t : σ → F} {g' : ℕ} (h : w536890 g t) (l : g ≤ g') : w536890 g' t :=
  h.imp fun _ u => ⟨u.1, w180293 l u.2.1, u.2.2⟩
theorem w941040 {g' : ℕ} (h : B.w889322 g y w) (l : g ≤ g') : B.w889322 g' y w := ⟨h.1, h.2.1.trans l, fun i => w182240 (h.2.2 i) l⟩
theorem w103851 (al : w655437) (h : B.w889322 g y w) (g1 : 1 ≤ g) (lam : Λ → ℚ) {n m : MvPolynomial (κ ⊕ Λ) ℤ} (a : v992012 g n)
    (b : v992012 g m) (z : ev w (fun l => (lam l : L)) m ≠ 0) :
    w272355 ℚ (T 8 g) y (ev w (fun l => (lam l : L)) n / ev w (fun l => (lam l : L)) m) := by
  obtain ⟨P, p1, p2, w042049, w182631⟩ := v957874 w lam a.1 b.1 z
  exact (al ℚ L τ κ g y w ⟨h.1, h.2.1, fun l => (h.2.2 l).elim fun H u => toq u.1 u.2.1.1 u.2.2⟩).1 P _ (p1.trans g1) p2 w042049 w182631
theorem w607639 {σ υ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ} {o : σ} {c : (σ → Fin (d + 1)) → υ} {n m : σ → MvPolynomial υ ℤ}
    (a : ∀ l, v992012 g (n l)) (b : ∀ l, v992012 g (m l)) (s : card σ ≤ g) :
    v992012 (g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1) (w130284 o (fun μ => X (c μ)) n m) :=
  w670820 (w528888 (a o) (w180293 (Nat.add_le_add_left (by simpa using Nat.pow_le_pow_right d.succ_pos s) _) (w863732 fun μ =>
    w528888 (w727740 _) (w180293 (Nat.mul_le_mul_right _ s) (w863732 fun l => w528888 (w180293 (Nat.mul_le_mul_right _ (μ l).is_le) (w590029 (a l) _))
      (w180293 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (w590029 (b l) _))).2)).1)) (w528888 (b o) (w180293
        ((Nat.mul_le_mul s (Nat.le_add_right _ (d * g))).trans (by omega)) (w863732 fun l => w590029 (b l) d).2))

theorem w518428 (al : w655437) (w959335 : w288750) (sp : w865545) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.w889322 g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (w915672 : ∀ c, card (Z c) ≤ g) (w747348 : ∀ a, v992012 g (F a))
    (w583709 : ∀ c l, v992012 g (n c l) ∧ v992012 g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), w179820 (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), w440010 w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ x : κ → E, w440010 w x → ¬w536890 (T 120 g) (x ∘ S) → ev x mu (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x mu (m c l) ≠ 0) →
        (∀ p : InfinitePlace E, (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) →
          1 ≤ N * p (ev x mu (n c (o c)) / ev x mu (m c (o c)))) ∧ ∀ p : FinitePlace E,
            (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) → p N ≤ p (ev x mu (n c (o c)) / ev x mu (m c (o c))) := by
  classical
  have a0 : ∀ j k, Le j (T k g) g := fun j k => Le.v570375 (w433651 k g)
  choose Q w087246 w105579 using fun c => w959335 ℚ L τ (Z c) (T 8 g) (w ∘ S) _ ⟨h.1, (add_le_add (le_of_add_le_left h.2.1) (w915672 c)).trans
    (w560616 1 0 ((a0 0 0).add (a0 0 0))), fun l => w103851 al h g1 lam (w583709 c l).1 (w583709 c l).2 (m0 c l)⟩ {o c}
      fun O a b => ⟨_, Finset.mem_singleton_self _, v c O a b⟩
  have d1 : Le 0 (T 39 g) (T 30 (T 8 g)) := Le.v570375 (v594492 le_rfl)
  generalize T 30 (T 8 g) = d at w087246 d1
  choose t ht using fun c => w673033 (w087246 c (o c)) fun l => ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l)
  have d2 : Le 3 (T 39 g) ((d + 1) ^ g) := (d1.add Le.v952775).pow (a0 _ _)
  have d3 := d1.mul (a0 _ _)
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ P, v992012 g P → v992012 g (r P)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu P, ev x mu (r P) = ev x (mu ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun P b => w956974 b _, fun _ _ x mu P => w595307 x mu _ _ P⟩
  obtain ⟨K, w450000, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, v992012 (T 46 g) (K c)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu c, (∀ l, ev x (mu ∘ inl) (m c l) ≠ 0) → (ev x mu (K c) = 0 ↔
        ev x (mu ∘ inl) (n c (o c)) / ev x (mu ∘ inl) (m c (o c)) * w648733 (fun μ => mu (inr ⟨c, μ⟩))
          (fun l => ev x (mu ∘ inl) (n c l) / ev x (mu ∘ inl) (m c l)) = 1) := by
    have s : g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1 ≤ T 46 g :=
      w560616 7 39 (((a0 _ _).add ((Le.add Le.v952775 ((a0 _ _).mul (d3.add d3))).add d2.mono)).add Le.v952775)
    refine ⟨fun c => w130284 (o c) (fun μ => X (inr (inr ⟨c, μ⟩))) (fun l => r (n c l)) fun l => r (m c l), fun c => w180293 s
      (w607639 (υ := κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) (d := d) (o := o c) (c := fun μ => inr (inr ⟨c, μ⟩))
        (fun l => hr.1 _ (w583709 c l).1) (fun l => hr.1 _ (w583709 c l).2) (w915672 c)),
      fun Ω _ x mu c z => ?_⟩
    have := w482321 (ev x mu) (d := d) (o := o c) (c := fun μ => X (inr (inr ⟨c, μ⟩))) (n := fun l => r (n c l))
      (m := fun l => r (m c l)) fun l => by rw [hr.2]; exact z l
    simpa only [hr.2, w660582] using this
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, w624511, w886459, w407511⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (w941040 h (w433651 _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (w915672 c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (w560616 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [w180293 (w433651 _ _) (hr.1 _ (w747348 none)), w180293 (w433651 _ _) (hr.1 _ (w747348 (some a))), w450000 c]) (by
      rintro (_ | a | c) <;> simp only [w362701, Option.elim, elim_inl, elim_inr, hr.2]
      · exact iff_of_false (fun z => (f none).1 z rfl) (· rfl)
      · exact iff_of_true ((f (some a)).2 nofun) nofun
      have := w105579 c
      rw [Finset.sum_singleton, ← ht] at this
      refine iff_of_true ((k L w _ c ?_).2 ?_) nofun
      exacts [m0 c, this])
  simp only [w362701, Option.elim, Sum.forall, elim_inl, elim_inr, hr.2] at u
  have l : T 60 (T 46 g) ≤ T 107 g := v594492 le_rfl
  have l' : T 60 (T 46 g) ≤ T 120 g := v594492 le_rfl
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, w624511, w886459.trans l', fun i => w407511 _⟩,
    by positivity, w560616 1 107 ((Le.v570375 (w560616 3 39 d2)).mul (Le.v570375 (w886459.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun x e z => ⟨fun i => z (w182240 ((u E (.id E) x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E x mu c i).1 ((u E (.id E) x e).1.2 c)
  exact ⟨fun p b => v418865 p (fun μ => (w407511 _).2 p) b this (Nat.pow_le_pow_right d.succ_pos (w915672 c)),
    fun p b => w950578 p (fun μ => (w407511 _).1) b this _⟩

end
end w858682.w105255
