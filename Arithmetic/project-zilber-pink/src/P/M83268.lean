import P.M37841
import P.M54671

set_option autoImplicit false
noncomputable section
namespace w581521.w882884.w915899
open Matrix w581521.w397618 w581521.w243304 w581521.L w399838.M.w564252
open w399838 (w123946 w265480 w733626)
open w933418 (v921748 w940399 Eqv w524132 w277309 v083616 v159054 v261831)
variable {D : w063846} {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} {p d d' R j : ℕ} {v : v921748 p} {g a : w427199 D.n ℚ} {F : ℕ → ℕ}

theorem w282855 (w072722 : w399838.M.w909851 F) (h : w399838.M.w269095 D c 𝔱 R) : ∃ (E E' : w427199 D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ (∀ i j, w123946 (F R) (E i j)) ∧
    (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ v926915 D.L (v337716 c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : v921748 p) δ, w568236 v c 𝔱 δ → ∃ l : _ → ℂ, v083616 δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨e, al, k⟩ := w072722 D c 𝔱 R h
  have b := h.2.1
  clear h
  let E : w427199 D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : w427199 D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ v926915 D.L (v337716 c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • v337716 c) (Submodule.smul_mem _ _ (w101330.2 fun φ =>
      w990276.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [w758509, ← v926915] at h
    have u := congrArg (· *ᵥ e i) (w246440 b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w w247127 w187560 using wt
  refine ⟨E, _, w, i, fun i j => al j i, w247127, dg _ _ w187560, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  choose l h' using fun i => (k i).2 _ (w320326 h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (v083616 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (w124005 δ _).symm.trans (congrArg v337716 ((w506176 δ a).trans (congrArg w729349 (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [w758509]; exact w187560 i) (h' i)⟩
theorem w863233 (ch : N.w722121) (m : c ∈ D.X) (hp : p.Prime) (hj : w940399 D D d' a) (h : w940399 D D d g) (r : v327689 (w254209 v) (D.pm c))
    (i : w493594 (w254209 v) (Complex.I • v337716 c)) (w425014 : v327689 (w254209 v) (v083616 a)) (w510753 : v327689 (w254209 v) (v083616 g⁻¹))
    (o : v.V.valuation (D.pm c * v083616 g⁻¹ * v083616 a * D.pm c + (1 - D.pm c) * v083616 g⁻¹ * v083616 a * (1 - D.pm c)).det = 1) :
    w493594 (w254209 v) (w596062 c (a⁻¹ * g)) := by
  obtain ⟨b, -, e, -⟩ := w281695 ch m (w138600 (w991288 hj) h)
  rw [Matrix.mul_inv_rev, w657196 hj, w728465, ← mul_assoc] at e
  exact solve hp ((r.mul w510753).mul w425014) (((v327689.v122109.v121055 r).mul w510753).mul w425014) r i b e o.not_lt
open MvPolynomial in
theorem w886700 {k : ℕ} (t : ℂ) (q a : w427199 D.n ℂ) (Ξ : Matrix (Fin D.n) (Fin k) ℂ) :
    (w689164 D.L (C t) (q.map C) (a.map C) (Ξ.map C *ᵥ X) : MvPolynomial (Fin k) ℂ).totalDegree ≤ 2 * D.n := by
  have u : w271790 1 (ad D.L _ (-(Ξ.map C *ᵥ X : _ → MvPolynomial (Fin k) ℂ))) := w522731 fun i => neg_mem
    (show ∑ l, C (Ξ i l) * X l ∈ _ from sum_mem fun l _ => by rw [C_mul']; exact Submodule.smul_mem _ _ (w598701 l))
  have z := fun q : w427199 D.n ℂ => w271790.c (ι := Fin k) (k := 0) q
  have := ((((z q).mul ((w271790.v122109.add u.up).add ((u.mul u).w942729 t))).mul (z a)).mul (z q)).add
    (((w271790.v122109.v121055 (z q)).mul (z a)).mul (w271790.v122109.v121055 (z q))).up
  rw [← pow_two] at this
  simpa only [w689164, zero_add, add_zero, Fintype.card_fin] using w242273 this.det
def w117227 (F : ℕ → ℕ) (R j : ℕ) {l m : Type} (M : Matrix l m ℂ) : Prop := ∀ a b, w123946 (F^[j] R) (M a b)
section
variable (w779923 : w265480 F) (B : w399838.w524132 R) {l m n : Type} {M M' : Matrix l m ℂ}
include w779923
theorem w844177 {j' : ℕ} (h : j ≤ j' := by omega) : F^[j] R ≤ F^[j'] R := Function.monotone_iterate_of_id_le w779923.m768693 h R
theorem w117227.up (h : w117227 F R j M) {j' : ℕ} (e : j ≤ j' := by omega) : w117227 F R j' M := fun a b => (h a b).up (w844177 w779923 e)
include B
theorem w774495 (j : ℕ) : 65536 ≤ F^[j] R := le_trans B (w844177 (j := 0) w779923)
theorem w117227.add (h : w117227 F R j M) (k : w117227 F R j M') : w117227 F R (j + 1) (M + M') := fun a b =>
  (w399838.M.w502888 (w774495 w779923 B j) (h a b) (k a b)).up (w779923.w636913.trans_eq (Function.iterate_succ_apply' F j R).symm)
theorem w117227.v121055 (h : w117227 F R j M) (k : w117227 F R j M') : w117227 F R (j + 1) (M - M') := fun a b =>
  (w779923.w392811 (h a b) (k a b) (w774495 w779923 B j)).up (Function.iterate_succ_apply' F j R).ge
variable [Fintype m] [DecidableEq m] (cd : Fintype.card m ≤ R)
omit [Fintype m] in
theorem w117227.v122109 : w117227 F R j (1 : Matrix m m ℂ) := fun a b => by
  rw [one_apply]; split_ifs
  exacts [by simpa using w399838.M.w436009 (K := ℂ) (w774495 w779923 B j) (c := 1) le_rfl, by simpa using w399838.M.w436009 (K := ℂ) (w774495 w779923 B j) (c := 0) zero_le_one]
include cd
theorem w117227.mul {N : Matrix m n ℂ} (h : w117227 F R j M) (k : w117227 F R j N) : w117227 F R (j + 1) (M * N) := fun a b =>
  (w779923.w471523 h k (cd.trans (w844177 (j := 0) w779923)) (w774495 w779923 B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem w117227.v308409 {E E' : Matrix m m ℂ} (h : w117227 F R j E) (e : E' * E = 1) : w117227 F R (j + 1) E' := fun a b =>
  (w779923.w543616 h e (cd.trans (w844177 (j := 0) w779923)) (w774495 w779923 B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem w117227.det {E : Matrix m m ℂ} (h : w117227 F R j E) : w123946 (F^[j + 1] R) E.det :=
  (w779923.w433939 h (cd.trans (w844177 (j := 0) w779923)) (w774495 w779923 B j)).up (Function.iterate_succ_apply' F j R).ge
end
theorem w531905 (w779923 : w265480 F) (B : w399838.w524132 R) (n : D.n ≤ R) {q a : w427199 D.n ℂ} (h : w117227 F R 3 q) (k : w117227 F R 2 a) (t : ℂ) :
    w123946 (F^[8] R) (w689164 D.L t q a 0) := by
  have cd : Fintype.card (Fin D.n) ≤ R := by simpa using n
  have r := (w117227.v122109 w779923 B).v121055 w779923 B h
  simpa [w689164, w611040] using (((((h.up w779923).mul w779923 B cd (k.up w779923)).mul w779923 B cd (h.up w779923)).add w779923 B
    ((r.mul w779923 B cd (k.up w779923)).mul w779923 B cd (r.up w779923))).det w779923 B cd :)
open MvPolynomial IsLocalRing in
theorem w114086 (ch : N.w722121) (t1 : w873909) (w779923 : w265480 F) (tor : w399838.M.w804198 F) (w072722 : w399838.M.w909851 F) (ce : w399838.M.w550986 F) (w331580 : w399838.M.w453791 F) :
    w399838.M.w069206 (w733626 F) := fun D c 𝔱 M R z ⟨M0, w654583, w202300⟩ => by
  classical
  have b := z.2.1
  have m : c ∈ D.X := b.1.1
  have w858269 := z.1.1
  have nR : D.n ≤ R := z.1.2.1.1
  have cn : Fintype.card (Fin D.n) ≤ R := by simpa using nR
  obtain ⟨E, E', w, i, w770846, w247127, e, hδ⟩ := w282855 w072722 z
  replace w770846 : w117227 F R 1 E := w770846
  have w082116 := w770846.v308409 w779923 w858269 cn i
  obtain ⟨k, ε, w451517, f⟩ := v236714 i w247127 e m
  have qq : w117227 F R 3 (D.pm c) := f ▸ w117227.mul w779923 w858269 (by simpa using (w451517.trans ((Nat.div_le_self _ 2).trans (rank_le_width _))).trans nR)
    (fun _ _ => w770846.up w779923 (j' := 2) (by decide) _ _) fun _ _ => w082116 _ _
  obtain ⟨s₀, s1, s2, w624511⟩ := ce D c 𝔱 R z
  let J := {x // x ∈ s₀}
  let a : J → {α // ∃ d, w940399 D D d α} := fun j => ⟨j.1, (s2 _ j.2).2⟩
  have w342685 : ∀ j, w117227 F R 1 (v083616 (a j).1) := fun j x y => w399838.M.w718058 ((s2 _ j.2).1 x y)
  have w365770 := fun j => (w342685 j).v308409 w779923 w858269 cn (w625542 (a j).2.choose_spec)
  have w582664 : ∀ {S : Subring ℂ}, v327689 S E → v327689 S E' → v327689 S (E.submatrix id ε) ∧ v327689 S (E'.submatrix ε id) ∧ v327689 S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ v327689.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => w689164 D.L (C 2⁻¹) ((D.pm c).map C) ((v083616 (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = w689164 D.L 2⁻¹ (D.pm c) (v083616 (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [w732134]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  refine w399838.M.w157990 (P := fun p v => ∀ j P, w399838.M.w053045 (F^[j] R) P → j ≤ 99 → P p v)
    (fun p hp t V l l' s j P h k => w399838.M.w978375 h (w779923.w382937 j k) p hp t V l l' s) (fun p v hp U δ ty => ?_) le_rfl
  have T := U 1 _ (tor D c 𝔱 M R z M0 w202300) (by decide)
  have U' := U 1 _ (w399838.M.w575378 w624511) (by decide)
  have w641148 : M + Fintype.card J * (Finset.univ.sup fun j => (Q j).totalDegree) < p := by
    have w971503 : w399838.w524132 (F R) := w774495 w779923 w858269 1
    exact U 2 _ (w399838.M.w978375 (w399838.M.w550606 _) ((w399838.w693945.ad w971503 (w399838.w693945.v381367 (w202300.trans (w779923.m768693 R))) (w399838.w693945.v665522 w971503 (w399838.w693945.v381367 (by simpa [J] using s1))
      ((Finset.sup_le fun j _ => w886700 _ _ _ _).trans (w399838.w693945.v665522 (j := 0) w971503 (w399838.K.P.v224196 w971503) (nR.trans (w779923.m768693 R)))))).trans w779923.w636913)) (by decide)
  have w744206 : ∀ {x : ℂ}, w123946 (F^[2] R) x → x ∈ w254209 v := fun h => U 3 _ (w399838.M.w978375 (w331580.w946110 h (w774495 w779923 w858269 2))
    (max_le (w844177 w779923) (Function.iterate_succ_apply' F 2 R).ge)) (by decide)
  have w277091 : v327689 (w254209 v) E := fun x y => w744206 (w770846.up w779923 (by decide) x y)
  have w311911 : v327689 (w254209 v) E' := fun x y => w744206 (w082116 x y)
  have w156232 : w493594 (w254209 v) (Complex.I • v337716 c) := fun x => w744206 ((w779923.w939312 (w399838.K.P.w962425 w858269 1 (by decide) (by simp)) (w584625 z.2.2.1 x) w858269).up
    (w844177 (j := 1) w779923))
  have r2 : (2 : ℂ)⁻¹ ∈ w254209 v := w744206 (w399838.K.P.w962425 (w774495 w779923 w858269 2) 16 le_rfl (by norm_num))
  have w425014 : ∀ j, (v327689 (w254209 v) (v083616 (a j).1) ∧ v327689 (w254209 v) (v083616 (a j).1⁻¹)) ∧ v.V.valuation (w689164 D.L 2⁻¹ (D.pm c) (v083616 (a j).1⁻¹) 0) = 1 := fun j =>
    ⟨⟨fun x y => w744206 ((w342685 j).up w779923 (by decide) x y), fun x y => w744206 (w365770 j x y)⟩,
      U 8 _ (w399838.M.w760419 (w531905 w779923 w858269 nR qq (w365770 j) _) (w281695 ch m (a j).2.choose_spec).2.2.2) (by decide)⟩
  obtain ⟨w421627, w365639, w039537⟩ := w582664 w277091 w311911
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, w374330⟩ := conj i w247127 e hp (w277091.le w454151) (w311911.le w454151) hk fl ul
  have := Nat.le_of_dvd M0 w654583
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, w089934 one_pos, w089934 one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 hk
    exact w991203.2 ⟨hp.pos, h1, h2, h3, w048594 hp hk c1, w048594 hp (w991288 hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, w196704 w654583 t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := w532367 (v := v) hp
  have cm : ∀ {x}, x ∈ w254209 v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, w454151 h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    w568660 (cm r2) (fun _ _ => cm (w039537 _ _)) (fun _ _ => cm ((w425014 j).1.2 _ _)) (v327689.v821038 (fun _ _ => cm (w421627 _ _)) fun x => ⟨X x, map_X ..⟩)
  have w983981 : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (w689164 D.L 2⁻¹ (D.pm c) (v083616 (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, w620971, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, w617143, w020316⟩ := v655071 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (w983981 j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (w425014 j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → w427199 D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, w940399 D D d (a' o)) ∧ v327689 (w254209 v) (v083616 (a' o)) ∧ v327689 (w254209 v) (v083616 (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, w089934 one_pos⟩, w717904 hp p.coprime_one_left (w089934 one_pos), w717904 hp p.coprime_one_left (w991288 (w089934 one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, w991288 h⟩, (w425014 j).1.2, (w657196 h).symm ▸ (w425014 j).1.1⟩
  let u := fun {ξ} (x : w493594 (w254209 v) ξ) y => (⟨_, w454151 (w365639.v821038 x y)⟩ : v.V)
  let w688233 := fun β (z : Option J × _) => β ∈ w572068.v549765 D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ w940399 D D d η ∧ w940399 D D d η' ∧ β * η = η' * δ ∧
    ∃ x : w493594 (w254209 v) (w596062 c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ w572068.v549765 D p M δ, ∃ z ∈ Z, w688233 β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have w209388 := fun {ξ} (x : w493594 (w254209 v) ξ) => w020316 (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := w365639.v821038 x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, w620971]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (w942729 t' v.lt)
    by_cases x : w493594 (w254209 v) (w596062 c (1 * η'))
    · exact ⟨_, (w209388 x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ : ∃ j, w493594 (w254209 v) (w596062 c ((a j).1⁻¹ * η')) := by
      obtain ⟨b, u, y⟩ := U' d η' o h'
      exact ⟨⟨b, u⟩, w863233 ch m hp (s2 b u).2.choose_spec h' w039537 w156232 (w425014 ⟨b, u⟩).1.1 (w717904 hp o (w991288 h')) y⟩
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (w209388 y).2 j ((w983981 j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ w596062 c ((a j).1⁻¹ * η') = _ from (w281695 ch m (w138600 r h')).1] at n
    exact (one_mul η').symm ▸ v187697 ch m hp h' r w039537 w156232 r2 (w425014 j).1.2 y n
  have B : ∀ β β' z, w688233 β z → w688233 β' z → v327689 v.V.toSubring (v083616 (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, w047157⟩ := ha z.1
    choose t t1 t2 using fun n => w827025 hp (sub_mem (w365639.v821038 x' n) (w365639.v821038 x n)) ((w620971 (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := w118672 ch m (w138600 r g) (w138600 r g') hk (w454151 r2) w374330 (by
      rw [Matrix.mul_inv_rev, w728465]; exact ((w717904 hp o (w991288 g)).mul w047157).le w454151) (w728465 .. ▸ (r1.mul (w717904 hp o' g')).le w454151)
      (fun n => w454151 (x n)) (fun n => w454151 (x' n)) (by
        rw [neg_add_eq_sub, ← (w281695 ch m (w138600 r g)).1, ← (w281695 ch m (w138600 r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.v821038 ((w421627.le w454151).v821038 t1))
    have := (((w717904 hp o h).le w454151).mul this).mul ((w717904 hp o' (w991288 h')).le w454151)
    rwa [← w728465, ← w728465, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), w840396 r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, w518282 h, one_mul, mul_assoc, mul_assoc,
      w518282 h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, w688233 β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (w617143.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos w451517)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, w728312 hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (w104452 r.1.2.1 (w136838 hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end w581521.w882884.w915899
