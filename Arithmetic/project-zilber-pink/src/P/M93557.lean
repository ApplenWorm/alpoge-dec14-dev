import P.M51359

set_option autoImplicit false
noncomputable section
namespace w837530.w589179
open w810138 w228282 w228282.w018871 MvPolynomial w056784
open w299695 (E)
attribute [local irreducible] w299695.E

theorem v477196 (w113447 : w697402) (w586492 : F.w579015) (p1 : w250134.w047994) {κ : Type} [Fintype κ] {j R v e w : ℕ} (w595790 : w299695.w524132 R)
    {f : κ → (Option (Fin v) → ℂ) → ℂ} (hf : ∀ c, v499387 e (f c)) (t : κ → ℂ) (I : Fin v → κ)
    (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w) (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R)
    (w915672 : 1 + (v + 1) * e ≤ R) (w905775 : 1 + j ≤ R) {y : Fin j → κ → ℂ}
    (hp : ∀ i c, f c (fun o => o.elim (y i c) fun l => y i (I l)) = 0 ∧ f c (fun o => o.elim (t c) fun l => y i (I l)) ≠ 0)
    (cc : Fin (w + 2) → Fin j → κ) (s₀ : ℂ) : ∃ G : MvPolynomial (Fin (w + 2)) ℤ, G ≠ 0 ∧ w720778 (E 2 R) G ∧
      (∃ k, G.IsHomogeneous k) ∧ aeval (s₀ • fun l => ∏ i, y i (cc l i)) G = 0 := by
  classical
  choose P d1 d2 using hf
  choose a ha using fun c => w781657 (d1 c)
  simp only [d2, ha] at hp
  generalize hu : (fun l => ∏ i, y i (cc l i)) = u
  have w067778 := w842100 (K := F.w340002) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : v207062 F.w340002 (Set.range t ∪ Set.range u) = K at w067778
  have w752815 : IsAlgClosed K := hK ▸ inferInstance
  have w975244 : ∀ c, t c ∈ K := fun c => hK ▸ w495455 (Or.inl ⟨c, rfl⟩)
  have w198964 : ∀ c, u c ∈ K := fun c => hK ▸ w495455 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 w067778).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases w024099 w113447 w586492 w595790 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (κ × (Option (Fin v) → Fin (e + 1))) ⊕ Fin j × κ)
    (by simp; omega) (by
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; omega)
    K Empty.elim (s • u) (Sum.elim (fun o => o.elim s fun x => a x.1 x.2) fun x => y x.1 x.2) with
    ⟨G, f1, f2, x₀, w207706⟩ | ⟨a', b', h1, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) G) = aeval (Sum.elim Empty.elim x) G :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    have w603763 := p1 _ (rename (Sum.elim Empty.elim id) G) (E 2 R) (2 ^ E 2 R) fun x ρ w223984 y2 => by
      rw [ev]; exact f1 _ ρ w223984 (by rintro (i | i); exacts [i.elim, y2 i])
    exact w617535 (f := rename (Sum.elim Empty.elim id) G) (fun z => w207706 (by rw [← ev, z, map_zero]))
      ⟨w603763.1, fun m => by exact_mod_cast w603763.2 m⟩ (u := u)
      (fun x => by_contra fun z => hs (w996827 (w399209 (w682469.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) G)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (w682469.v910903 _).mul (w682469.v910903 _))
        w198964 (t := x) ((w182879 _ _).trans ((ev _).trans f2)) fun y => z ((w182879 _ _).symm.trans y)))) s₀
  exfalso
  generalize hL : v207062 K (Set.range (Sum.elim (fun o => b' (.inl o)) fun x : Fin j × Fin v => b' (.inr (x.1, I x.2)))) = L
  have w967804 : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' (.inl o) ∈ L := fun o => hL ▸ w495455 ⟨.inl o, rfl⟩
  have w904413 : ∀ i c, b' (.inr (i, c)) ∈ L := fun i c => by
    refine w996827 (w399209 (w682469.v078602 Finset.univ fun m => (w682469.const (bL (some (c, m)))).mul
      (w682469.v227210 Finset.univ fun o => w029063 (w682469.v910903 o) (m o))) (x := fun l => b' (.inr (i, I l)))
      (fun l => hL ▸ w495455 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => (hp i c).2 ?_)
    · have key := h3 _ (w341306.v078602 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((w493005.v910903 (Sum.inr (Sum.inl (some (c, m))))).mul
        (w493005.v227210 Finset.univ fun o : Option (Fin v) => (w493005.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, c))))
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o <;> exact w493005.v910903 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using w915672)) (by simpa using c2))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key (hp i c).1
    · have key := h4 _ (w682469.v078602 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (w682469.v910903 (Sum.inr (Sum.inl (some (c, m))))).mul
        (w682469.v227210 Finset.univ fun o : Option (Fin v) => w029063 (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o; exacts [w682469.const (w975244 c), w682469.v910903 _]) (m o)))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (w341306.v121055 ((w493005.v910903 (Sum.inl (Sum.inr l))).mono (by omega)) (((w493005.v910903 (Sum.inr (Sum.inl none))).mul
        (w493005.v227210 Finset.univ fun i => w493005.v910903 (Sum.inr (Sum.inr (i, cc l i))))).mono (by simpa using w905775)) (by omega))
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [← hu]; exact sub_self _))]
    exact mul_mem (bL _) (prod_mem fun i _ => w904413 i _)
  rw [← hL] at mem
  have := v728609 h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
  omega
end w837530.w589179
