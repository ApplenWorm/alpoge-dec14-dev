import P.M51359

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix MvPolynomial w056784
open w299695 (w524132 E w981314 w042895 Le v791119 w938564 w633640 w848451 w579519)
open w810138.w250134 (w418758)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] w228282.co w299695.E
variable (w113447 : w697402) (w586492 : F.w579015) (p1 : w250134.w047994) {j M M' R v : ℕ} (w595790 : w299695.w524132 R) (hM : 0 < M') (w841755 : w521616 g r M' (w102747 g M'))
  (eq : w703694 g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → w247873 (g * j) (r * j) M' → w247873 g r M'}
  (hπ : ∀ p : Fin j → w300491 (g + r), (∀ i, p i ∈ w982834 g r) →
    w283160 j p ∈ w982834 (g * j) (r * j) ∧ ∀ k, co M' (w283160 j p) k = ∏ i, co M' (p i) (π i k))
  {ι : w247873 g r M → w247873 g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : w247873 g r M} {I : Fin v → w247873 g r M}
include hπ in
theorem w088270 {p : Fin j → w300491 (g + r)} {c : w247873 g r M'} (hp : ∀ i, p i ∈ w982834 g r ∧ co M' (p i) c ≠ 0) :
    co M' (w283160 j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.v343061 (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem w574729 (p1 : w250134.w047994) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : w418758 f Z (2 ^ Z)) : w720778 Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include w113447 w586492 p1 w595790 hM w841755 eq c0 hπ hι
theorem v477196 (al : ∀ T ∈ w982834 g r, w854883 F.w340002 (co M T) (co M' T)) {e w : ℕ} {f : w247873 g r M → (Option (Fin v) → ℂ) → ℂ}
    (hf : ∀ c, v499387 e (f c)) (t : w247873 g r M → ℂ) (hw : Fintype.card (w247873 g r M) * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card (w247873 g r M') ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (w915672 : 1 + (v + 1) * e ≤ R) (w905775 : 1 + j ≤ R)
    {p : Fin j → w300491 (g + r)} (hp : ∀ i, p i ∈ w982834 g r ∧ co M (p i) c₀ ≠ 0 ∧ ∀ c,
      f c (fun o => o.elim (F.v343061 (co M) c₀ (p i) c) fun l => F.v343061 (co M) c₀ (p i) (I l)) = 0 ∧
      f c (fun o => o.elim (t c) fun l => F.v343061 (co M) c₀ (p i) (I l)) ≠ 0) :
    w283160 j p ∈ w678417 (g * j) (r * j) M' w (E 2 R) := by
  classical
  have w022064 : ∀ T k, F.v343061 (co M) c₀ T k = F.v343061 (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.v343061, hι]
  have hp' : ∀ i, p i ∈ w982834 g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨(hp i).1, hι _ _ ▸ (hp i).2.1⟩
  refine ⟨(hπ p fun i => (hp i).1).1, fun cc => ?_⟩
  choose P d1 d2 using hf
  choose a ha using fun c => w781657 (d1 c)
  simp only [d2, ha, w022064] at hp
  obtain ⟨u, hu⟩ : ∃ u, u = fun l => ∏ i, F.v343061 (co M') (ι c₀) (p i) (π i (cc l)) := ⟨_, rfl⟩
  have w067778 := w842100 (K := F.w340002) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : v207062 F.w340002 (Set.range t ∪ Set.range u) = K at w067778
  have w752815 : IsAlgClosed K := hK ▸ inferInstance
  have w975244 : ∀ c, t c ∈ K := fun c => hK ▸ w495455 (Or.inl ⟨c, rfl⟩)
  have w198964 : ∀ c, u c ∈ K := fun c => hK ▸ w495455 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 w067778).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases w553143 w113447 w586492 w595790 hM w841755 eq c0 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (w247873 g r M × (Option (Fin v) → Fin (e + 1))))
    (by simp; omega) (by simp only [Fintype.card_option, Fintype.card_prod (w247873 g r M), Fintype.card_fun, Fintype.card_fin]; omega)
    K (ι c₀) Empty.elim (s • u) (fun o => o.elim s fun x => a x.1 x.2) hp' with ⟨F, f1, f2, y, w207706⟩ | ⟨a', b', p', h1, h2, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) F) = aeval (Sum.elim Empty.elim x) F :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    obtain ⟨F', x⟩ := w617535 (f := rename (Sum.elim Empty.elim id) F) (fun z => w207706 (by rw [← ev, z, map_zero]))
      (w574729 p1 fun x ρ w223984 y2 => by rw [ev]; exact f1 _ ρ w223984 (by rintro (i | i); exacts [i.elim, y2 i])) (u := u)
      (fun x => by_contra fun z => hs (w996827 (w399209 (w682469.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) F)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (w682469.v910903 _).mul (w682469.v910903 _))
        w198964 (t := x) ((w182879 _ _).trans ((ev _).trans f2)) fun y => z ((w182879 _ _).symm.trans y))))
      (∏ i, co M' (p i) (ι c₀))
    exact ⟨F', by rw [w088270 hπ hp']; rw [hu] at x; exact x⟩
  exfalso
  generalize hL : v207062 K (Set.range (Sum.elim b' fun x : Fin j × Fin v => F.v343061 (co M') (ι c₀) (p' x.1) (ι (I x.2)))) = L
  have w967804 : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' o ∈ L := fun o => hL ▸ w495455 ⟨.inl o, rfl⟩
  have w904413 : ∀ i c, co M (p' i) c / co M (p' i) c₀ ∈ L := fun i c => by
    rw [hι, hι]
    refine w996827 (w399209 (w682469.v078602 Finset.univ fun m => (w682469.const (bL (some (c, m)))).mul
      (w682469.v227210 Finset.univ fun o => w029063 (w682469.v910903 o) (m o))) (x := fun l => F.v343061 (co M') (ι c₀) (p' i) (ι (I l)))
      (fun l => hL ▸ w495455 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => ((hp i).2.2 c).2 ?_)
    · have key := h3 _ (w341306.v078602 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((w493005.v910903 (Sum.inr (Sum.inl (some (c, m))))).mul
        (w493005.v227210 Finset.univ fun o : Option (Fin v) => (w493005.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, ι c))))
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o <;> exact w493005.v910903 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using w915672)) (by simpa using c2))
      simp only [v512875, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key ((hp i).2.2 c).1
    · have key := h4 _ (w682469.v078602 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (w682469.v910903 (Sum.inr (Sum.inl (some (c, m))))).mul
        (w682469.v227210 Finset.univ fun o : Option (Fin v) => w029063 (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o; exacts [w682469.const (w975244 c), w682469.v910903 _]) (m o)))
      simp only [v512875, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (w341306.v121055 ((w493005.v910903 (Sum.inl (Sum.inr l))).mono (by omega)) (((w493005.v910903 (Sum.inr (Sum.inl none))).mul
        (w493005.v227210 Finset.univ fun i => w493005.v910903 (Sum.inr (Sum.inr (i, π i (cc l)))))).mono (by simpa using w905775)) (by omega))
    simp only [v512875, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [hu]; exact sub_self _))]
    refine mul_mem (bL _) (prod_mem fun i _ => w996827 (w532189 (w441961 (w374978 L) fun c c' => ?_) (al _ (h2 i).1 _ _)))
    rw [← div_div_div_cancel_right₀ (hι _ _ ▸ (h2 i).2 : co M (p' i) c₀ ≠ 0)]
    exact div_mem (w904413 i _) (w904413 i _)
  rw [← hL] at mem
  have := v728609 h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod (w247873 g r M), Fintype.card_prod (Fin j),
    Fintype.card_fun, Fintype.card_fin] at this
  omega

end w228282.w018871
