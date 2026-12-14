import P.M37642

set_option autoImplicit false
noncomputable section
namespace w399838.M.w342249
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 Matrix MvPolynomial w060607
attribute [local irreducible] w857491
variable {F : ℕ → ℕ} (g : w265480 F) {T : w534253} {m : T.w558391} {R : ℕ}
include g
theorem w115587 (fl : v003300 F) (ne : w273120 F) (h : v132643 m R) (o : m.w388782 ⊤) : Ab (F (F (F R))) fun _ V => m.w388782 V := fun p a b V c i => by
  classical
  have l : R ≤ F R := w020604 g 0 R
  have w747348 : 65536 ≤ F R := le_trans h.1 l
  have w097175 : ∀ c, aeval m.z (monomial c (1 : w340002)) = m.v454453 c := fun c => by rw [aeval_monomial, map_one, one_mul]; rfl
  obtain ⟨G, g1, g2⟩ : ∃ G : Finset (MvPolynomial m.κ w340002), G.card ≤ F (F R) ∧
      ∀ P, P ∈ G ↔ v071449 (F R) P ∧ (aeval m.z P = 0 ∨ ∃ c ∈ m.χ, monomial c 1 = P) := by
    obtain ⟨f, n⟩ := w419881.w038129 (σ := m.κ) (w419881.w230733 (K := w340002) (F R)) (F R)
    exact ⟨f.toFinset.filter _, (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ f).ge.trans (n.trans ((v049081 ((w419881.w754396 _).trans
      (Nat.le_add_right _ 2)) ((v049081 (x := F R) (by omega) (h.2.1.trans (by omega))).trans ((w180749 2 _).trans (Nat.le_add_right _ 2)))).trans
        ((w461592 (k := 4) w747348).trans (w020604 g 1 _))))), fun P => Finset.mem_filter.trans (and_congr_left' f.mem_toFinset)⟩
  obtain ⟨N, u, e⟩ := o i
  choose P q using fun c => m.w349825 (S := (aeval m.z : _ →ₐ[w340002] T.R).range.toSubring) (fun c _ => Subalgebra.algebraMap_mem _ c)
    (fun i => ⟨X i, aeval_X _ i⟩) (u c).2
  replace q : ∀ c, aeval m.z (P c) = u c := q
  obtain ⟨x, hx⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show X i ^ N ∈ Ideal.span (Set.range (Subtype.val : G → _)) by
    rw [← sub_add_cancel (X i ^ N) (∑ c ∈ m.χ, P c * monomial c 1)]
    refine add_mem (((ne T m R h).1.trans_le (Ideal.span_mono (t := .range (Subtype.val : G → _)) fun P k =>
      ⟨⟨P, (g2 P).2 ⟨k.1, .inl k.2⟩⟩, rfl⟩)) (RingHom.mem_ker.2 (by
      simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, q, w097175, e, sub_self]))) (sum_mem fun c k => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨⟨_, (g2 _).2 ⟨⟨(totalDegree_monomial_le _ _).trans (((m.w872670.2 c k).trans_le h.2.2.1).trans l), fun d => ?_⟩,
          .inr ⟨c, k, rfl⟩⟩⟩, rfl⟩))
    rw [coeff_monomial]
    split_ifs
    exacts [by simpa using w511838 (K := w340002) (R := F R) (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega), w031921 (by omega)])
  replace hx : ∀ j, ((of fun (_ : Unit) (j : G) => j.1) *ᵥ x) j = X i ^ N := fun _ => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hx
  obtain ⟨y, w223984, y2⟩ := fl m.κ Unit G _ (of fun _ j => j.1) (w747348.trans (w020604 g 0 _)) (h.2.1.trans (l.trans (w020604 g 0 _)))
    ((Fintype.card_coe G).trans_le g1) (fun _ j => w172116 ((g2 _).1 j.2).1 (w020604 g 0 _)) p a b V c ⊤ le_top x fun j d => ⟨by
      rw [hx, X_pow_eq_monomial, coeff_monomial]; split_ifs; exacts [one_mem _, zero_mem _], trivial⟩
  have : m.z i ^ N ∈ Submodule.span (m.A V ⊤) (m.v454453 '' m.χ) := by
    rw [← aeval_X (R := w340002) m.z i, ← map_pow, ← hx (), ← w223984, mulVec, dotProduct, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, mul_comm]
    refine Submodule.smul_mem _ (⟨aeval m.z (y j), ?_⟩ : m.A V ⊤) (?_ : aeval m.z j.1 ∈ _)
    · rw [aeval_def, eval₂_eq]
      exact sum_mem fun d _ => mul_mem (m.w320738 (y2 j d).1) (m.w583846 V d)
    obtain k | ⟨c, k, k'⟩ := ((g2 _).1 j.2).2
    · rw [k]; exact zero_mem _
    · rw [← k', w097175]; exact Submodule.subset_span ⟨c, k, rfl⟩
  exact ⟨N, ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 this).imp fun _ => Eq.symm⟩
omit g in
theorem w733211 {α β : Type} [v405338 ℂ α] [v405338 ℂ β] {S : β × α → Prop} (h : w671894 R S) : w671894 R fun w : α × β => S w.swap := fun _ a _ a' e =>
  have k : ∀ (a : α × β) (P : MvPolynomial (v405338.ι ℂ (β × α)) ℂ), w399838.ev a (rename Sum.swap P) = w399838.ev a.swap P := fun a P =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  h () a.swap () a'.swap fun P Q p q => by
    rw [← k a P, ← k a Q, ← k a' P, ← k a' Q]
    exact e _ _ (w100780 Sum.swap_leftInverse.injective p) (w100780 Sum.swap_leftInverse.injective q)
theorem w648733 (en : w530540 F) (w341874 : w447751 F) (h : v132643 m R) {m' : T.w558391} (h' : v132643 m' R) {γ : T.G} {ξ : T.X} (j : v893965 ξ) (s : w413139 m R m' γ) :
    w413139 m' (F (F (F R))) m γ⁻¹ := fun i => by
  have l : R ≤ F R := w020604 g 0 R
  have w := K.v783589.w180934 (m'.κ → ℂ) (m.κ → ℂ) (F R) (le_trans h.1 l) (w405148.trans_le (h'.2.1.trans l)) (w405148.trans_le (h.2.1.trans l)) _
    (w733211 (w341874 T m R h _ _ h'.2.1 s)) () (w594299 m' (γ • ξ)) (w594299 m ξ) ⟨ξ, Prod.ext rfl (funext fun i => w133477 γ ξ (m'.z i))⟩
  have w379032 := Set.Finite.pi' fun i => v892529 m' (T.ρ γ (m.z i)) (γ • ξ)
  replace w := w504751 (w.2 (w379032.countable.mono (by
    rintro b ⟨x, e⟩ i
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact ⟨γ • x, (funext fun i => (w133477 γ x (m'.z i)).symm).trans e, T.w231077 γ (m.z i) x⟩))).1 (w020604 g 2 (F R))
  refine (en T m' _ (w249396 h' (l.trans (w020604 g 0 (F R)))) _).1 (γ • ξ) (fun _ _ e => (T.ρ γ⁻¹).injective (j (by rw [w133477, w133477]; exact e))) ?_
  rw [w133477, inv_smul_smul]
  exact fun _ => w (i, ())
theorem w124419 (w415444 : w581521.w701186.w830746) (r1 : w758404 F) (fl : v003300 F) (ne : w273120 F) (en : w530540 F) (w341874 : w447751 F) : M.w830746 (w733626 F) := fun T m R h => by
  have x : ∀ j, j ≤ 99 → F^[j] R ≤ w733626 F R := fun j h => v817048 g j h
  refine ⟨fun m' γ h' s => ?_, fun x k p a b V c => w074953.2 ⟨fun i => ?_, ((m.w715738 _).1 ⟨x, rfl⟩).1.imp fun _ => .imp_right fun u i w => ?_⟩,
    fun o => w532418 (w115587 g fl ne h o) (x 3 (by omega))⟩
  rotate_left
  · exact (w564252.w468156 (z := w594299 m x i) K.v783589.w085240 a b c (k (i, ()))).trans_le (by split_ifs <;> simp)
  · exact (map_one _).trans_le ((w564252.w468156 (z := w594299 m x i) K.v783589.w085240 a b c (k (i, ()))).trans (if_neg (u i w))).ge
  have l : R ≤ F R := w020604 g 0 R
  have w079641 : R ≤ F (F R) := l.trans (w020604 g 0 (F R))
  have w862646 : F (F (F R)) ≤ w733626 F R := x 3 (by omega)
  have w838305 : F (F R) ≤ w733626 F R := x 2 (by omega)
  have w747348 : w524132 (F R) := le_trans h.1 l
  have c := w405148.trans_le (h.2.1.trans l)
  have c' := w405148.trans_le (h'.2.1.trans l)
  obtain ⟨-, ⟨ξ, j⟩, -⟩ := ne T m R h
  have w022064 : ∀ x, w816339 ℂ (F R) (w594299 m x) (w594299 m' (γ • x)) := fun x i => by
    have := ((en T m R h _).2 (s i.1)).1 x
    rw [w133477] at this
    exact this ()
  have s' := w648733 g en w341874 h h' j s
  refine ⟨fun i => w657114 (s' i) w862646, fun f k => w657114 ((en T m _ (w249396 h w079641) _).1 ξ j ?_) w862646, fun x k i => w758391
    (K.v783589.w761550.1 _ _ _ w747348 c c' (w594299 m x) (w594299 m' (γ • x)) (fun i => w758391 (k i) l) (w022064 x) i) ((w020604 g 1 (F R)).trans w838305),
    fun p a b V d => ⟨fun f => ⟨fun k => ?_, fun k => ?_⟩, fun x => ?_⟩⟩
  · rw [w133477]
    exact r1 _ _ _ w747348 c c' _ _ _ (w022064 ξ) (w230127 (((en T m' R h' f).2 k).1 (γ • ξ)))
  · rw [← v153280 γ⁻¹ f, inv_inv]
    exact w863625 (T.ρ γ⁻¹).toAlgHom (fun i => w532418 ((en T m R h _).2 (s i)).2.1 (w079641.trans w838305) p a b V d) k
  · rw [← inv_inv γ]
    exact w863625 (T.ρ γ⁻¹⁻¹).toAlgHom (fun i => w532418 ((en T m' _ (w249396 h' (w079641.trans (w020604 g 0 (F (F R))))) _).2 (s' i)).2.1 w862646 p a b V d) k
  have e : ∀ V x, (m'.w300491 V (γ • x) ↔ m.w300491 V x) ↔ (w719490 m'.χ V (fun i => T.ev x (T.ρ γ⁻¹ (m'.z i))) ↔ w719490 m.χ V (w594299 m x)) := fun V x => by
    simp only [w133477, w074953]; rfl
  exact (e V x).2 (w532418 (w779923 g w341874 h _ h'.2.1 s (fun V w => w719490 m'.χ V w.2 ↔ w719490 m.χ V w.1) (fun _ _ _ _ k u =>
    (k.v958648 _ fun i => .inr (i, ())).symm.trans (u.trans (k.v958648 _ fun i => .inl (i, ())))) (w339835.w057683 ((w415444 T m m').1 γ)
      fun _ V k x => (e V x).1 (k.2 x))) w838305 p a b V d x)
end w399838.M.w342249
