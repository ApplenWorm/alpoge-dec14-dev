import P.M19736

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w710869
open Matrix w063846
open L (w954675)
open w692049 (v080436 w277309 w962158)
open w399838.w958190 (v817012)
section
variable {n p : ℕ}
theorem w276877 {q : w661628 p} {N M : ℕ} {a : w427199 n (w119390 p)} (d : N ∣ M) (h : w153377 q 1 ((N : w119390 p) • a)) : w153377 q 1 ((M : w119390 p) • a) := fun i j =>
  ((norm_mul (M : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_right (w631263 q d) (norm_nonneg _))).trans
    ((norm_mul (N : ℚ_[q.1.1]) _).symm.trans_le (h i j))
theorem w043961 {G : Type} [Group G] {w η t : G} (h : Commute (w⁻¹ * η * w) t) : Commute η (w * t * w⁻¹) := by
  have := h.map (MulAut.conj w)
  rwa [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
theorem w958127 {ι : Type} (t : ι → U n p) (Z : U n p → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, (∃ M, ∀ k : ℕ, w015127 M (t i ^ k)) ∧ Z (t i) ∧ ∀ η, Z η → Commute η (t i)) :
    ∃ (T : Subgroup (U n p)) (N : ℕ), (∀ i ∈ s, t i ∈ T) ∧ ∀ a ∈ T, w015127 N a ∧ ∀ η, Z η → Commute η a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, 1, by simp, by
      rintro _ rfl
      exact ⟨w433190.2 fun _ => ⟨w701782, w701782⟩, fun _ _ => .one_right _⟩⟩
  | cons i s m ih =>
    obtain ⟨T, N, a, b⟩ := ih fun j k => h j (Finset.mem_cons_of_mem k)
    obtain ⟨⟨M, c⟩, z, d⟩ := h i (Finset.mem_cons_self _ _)
    refine ⟨⟨⟨⟨{x | ∃ a ∈ T, ∃ k : ℤ, x = a * t i ^ k}, ?_⟩, 1, one_mem _, 0, by simp⟩, ?_⟩, N * M,
      (Finset.forall_mem_cons _ _).2 ⟨⟨1, one_mem _, 1, by simp⟩, fun j k => ⟨_, a j k, 0, by simp⟩⟩, ?_⟩
    · rintro _ _ ⟨x, u, k, rfl⟩ ⟨y, v, l, rfl⟩
      exact ⟨_, mul_mem u v, k + l, by rw [_root_.zpow_add, (((b y v).2 _ z).zpow_left k).mul_mul_mul_comm]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      exact ⟨_, inv_mem u, -k, by rw [← (((b x u).2 _ z).zpow_left k).eq, _root_.mul_inv_rev, _root_.zpow_neg]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      refine ⟨(b x u).1.mul ?_, fun η e => ((b x u).2 η e).mul_right ((d η e).zpow_right k)⟩
      obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
      exacts [(c k).v376620 (_root_.zpow_natCast _ _).symm, (c k).v308409.v376620 (by rw [_root_.zpow_neg, _root_.zpow_natCast])]
end
variable {D : w063846} {C : D.v410370} {p : ℕ}
theorem w356084 {x : (w427199 D.n ℚ)ˣ} {d : ℕ} (h : D.Hom D x.1) (d0 : 0 < d) (a : ∃ A, w277309 A = (d : ℚ) • x.1) (b : ∃ A, w277309 A = (d : ℚ) • x⁻¹.1) :
    w933418.w940399 D D d x.1 := K.w991203.2 ⟨d0, coe_units_inv x ▸ x.mul_inv, h, B.w468747 h ((isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero, a,
  coe_units_inv x ▸ b⟩

theorem w351724 : w399838.w958190.w008321 := fun D C p hp e h3 c1 c2 w915672 w905775 w383179 grp red rat w546767 w048175 P γ θ g N N₁ N₂ T ⟨⟨b, bs⟩, w456816, hg⟩ w139606 hT ι s t ht l =>
    by_contra fun no => by
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, w015127 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => (red.2.1 P Q).2
  have w812428 := w880289 hp.out hg.2.1 (w475503 bs.2.2.2.1) hg.2.2.1
  have w275626 : w381933 e γ θ γ := ⟨w892388 bs.2.2.2.1, .refl _, w456816.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | w381933 e γ θ η ∧ v035323 P (P.v475459 η.1) ∧ ∃ t ∈ T, w015127 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (w734951 (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').v376620 (w121477 ((hT _ c').2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (w560685 (P := P)).symm ▸ (r2 _ _ w456816.2.1).2.1 _ (.inl (r2 _ _ w456816.2.1).1), 1, T.one_mem,
        (w812428.pow 0).v376620 (by group)⟩ }
  have hS := w048175 P b γ (S.map (Units.coeHom _)) (N₂ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).1.v308409.mul ((hg.2.1.mul d).mul hg.2.1.v308409)).v376620 (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have := w581521.w710869.v255836 s (fun i j => ∃ η ∈ S, w015127 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g)) (B := (3 * N * p) ^ w905775) (fun s' w833695 l => ?_) fun j _ =>
    ⟨(w320785 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.v308409).v376620 (by group))).trans hS,
      (w320785 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.v308409.mul d).v376620 (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have w838305 : 3 * N * p ≤ N * p * (N * p) := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have w862646 : 2 * p ^ w383179 + 1 ≤ N * p * (N * p) ^ w383179 := (show _ ≤ 3 * p ^ w383179 by have := pow_pos hp.out.pos w383179; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    exact l.not_ge (this.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left w838305 _) w862646).trans_eq (by generalize N * p = X; ring)))
  have w568198 := fun i (m : i ∈ s') => (ht i (w833695 m)).1
  have key : ∀ i x M, Commute x (t i) → w015127 M (g⁻¹ * x * g) → w541669 M ((t i * g).1⁻¹ * x.1 * (t i * g).1) :=
    fun i x M c d => coe_units_inv (t i * g) ▸ d.v376620 (y := (t i * g)⁻¹ * x * (t i * g)) (by
      conv_lhs => rw [← c.symm.inv_mul_cancel]
      group) rfl
  obtain ⟨i, m768693, j, w353001, ne, κ, w753216, h⟩ := w546767 _ _ γ θ ι _ (fun _ => P) (fun i => (t i * g).1) ⟨three_pos, dvd_rfl, K.w915672 h3⟩
    l w456816.1 fun i m => ⟨(rat P b γ bs).1, w456816.2.1, K.w893178 (ht i (w833695 m)).2 w139606, key i γ 1 ((hT _ (w568198 i m)).2 _ (.inr w275626)) w812428,
      key i θ N ((hT _ (w568198 i m)).2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ w753216
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h
  have d : w015127 1 (g⁻¹ * ((t i)⁻¹ * (t i * g * κ * (t j * g)⁻¹) * t j) * g) := (w475503 w753216).v376620 (by group)
  have z : w381933 e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, m768693, j, w353001, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _, T.mul_mem (T.inv_mem (w568198 i m768693)) (w568198 j w353001),
    d.v376620 (by rw [mul_assoc (t i)⁻¹, ((hT _ (w568198 j w353001)).2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

section
variable [hp : Fact p.Prime] (w110666 : E.w416950) (w597550 : E.w102596 D) (h3 : 3 < p)
include w110666 w597550 h3
theorem w620623 {x : (w427199 D.n ℚ)ˣ} {F N₁ : ℕ} (hx : D.Hom D x.1) (sp : (minpoly ℚ x.1).Separable) (w042989 : 0 < F) (n0 : 0 < N₁)
    {𝒪 : Submonoid (w427199 D.n ℚ)} (b : ∀ o ∈ 𝒪, ∃ A, w277309 A = (N₁ : ℚ) • o) (o : (F : ℚ) • x.1 ∈ 𝒪 ∧ (F : ℚ) • x⁻¹.1 ∈ 𝒪) :
    ∃ t : U D.n p, t.1 ∈ w234091 D p ∧ (∀ q : w661628 p, ¬ q.1.1 ∣ F → ev q t = ev q (w705934 p (x ^ v817012 D.n))) ∧
      (∀ η, Commute η (w705934 p x) → Commute η t) ∧ ∃ M, ∀ k : ℕ, w015127 M (t ^ k) := by
  classical
  choose τ t1 t2 j w823203 using fun q : w661628 p => w399838.w958190.w249622 _ D.L q.1.1 (ev q (w705934 p x)) (L.w084195 D.mem) (w883293 _ (w883293 _ hx.1))
    ⟨_, sp.map (f := algebraMap ℚ _), by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℚ_[q.1.1]).mapMatrix x.1 _).trans (by rw [minpoly.aeval, map_zero])⟩
  have ind : ∀ S : Finset (w661628 p), ∃ σ : U D.n p, σ.1 ∈ w234091 D p ∧ ∀ q, ev q σ = if q ∈ S then τ q else 1 := fun S => by
    induction S using Finset.cons_induction with
    | empty => exact ⟨1, K.w676386 K.w290344, by simp⟩
    | cons q S m ih =>
      obtain ⟨σ, a, c⟩ := ih
      obtain ⟨ρ, r1, r2⟩ := B.w329327 h3 w110666 w597550 (t1 q)
      obtain ⟨ρ, rfl⟩ := (B.w606218 h3 r1).1
      refine ⟨σ * ρ, K.w893178 a r1, fun q' => ?_⟩
      rw [map_mul, c]
      obtain rfl | ne := eq_or_ne q' q
      · rw [if_neg m, if_pos (Finset.mem_cons_self _ _), one_mul]; exact Units.ext r2.1
      · rw [show ev q' ρ = 1 from Units.ext (r2.2 q' ne), mul_one]; simp [ne]
  obtain ⟨S, hS⟩ : ∃ S : Finset (w661628 p), ∀ q, q ∈ S ↔ q.1.1 ∣ F := ⟨F.divisors.preimage (·.1.1) fun _ _ _ _ e => Subtype.ext (Subtype.ext e),
    fun q => Finset.mem_preimage.trans (Nat.mem_divisors.trans (and_iff_left w042989.ne'))⟩
  obtain ⟨σ, a, c⟩ := ind S
  have e1 : ∀ q : w661628 p, ¬ q.1.1 ∣ F → ev q (w705934 p x ^ v817012 D.n * σ) = ev q (w705934 p (x ^ v817012 D.n)) := fun q m => by
    rw [map_mul, c, if_neg (mt (hS q).1 m), mul_one, map_pow (w705934 p)]
  refine ⟨w705934 p x ^ v817012 D.n * σ, K.w893178 (B.w905408 (K.w803180 (w356084 hx (mul_pos n0 w042989) (by rw [Nat.cast_mul, mul_smul]; exact b _ o.1)
    (by rw [Nat.cast_mul, mul_smul]; exact b _ o.2))) _) a, e1, fun η k => (k.pow_right _).mul_right (Units.ext (w231635 fun q =>
      congrArg Units.val (show ev q _ = ev q _ from ?_))), N₁ * ∏ q ∈ S, q.1.1 ^ j q, fun k => v779951.2 ⟨mul_pos n0 (Finset.prod_pos fun q _ =>
        pow_pos q.1.2.pos _), fun q => ?_⟩⟩
  · rw [map_mul, map_mul, c]
    split_ifs
    exacts [t2 q _ (k.map (ev q)), Commute.one_right _]
  by_cases m : q.1.1 ∣ F
  · have e2 : ev q ((w705934 p x ^ v817012 D.n * σ) ^ k) = (ev q (w705934 p x) ^ v817012 D.n * τ q) ^ k := by
      rw [map_pow, map_mul, c, if_pos ((hS q).2 m), map_pow]
    have : ∀ y : U D.n p, (∀ u v, ‖(ev q y).1 u v‖ ≤ q.1.1 ^ j q) → w153377 q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : w119390 p) • y.1) := fun y r =>
      w276877 ((Finset.dvd_prod_of_mem (fun q : w661628 p => q.1.1 ^ j q) ((hS q).2 m)).mul_left _) fun u v =>
        ((norm_mul ((q.1.1 ^ j q : ℕ) : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_left (r u v) (norm_nonneg _))).trans_eq (by
          rw [Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.1.2.ne_zero), one_pow])
    exact ⟨this _ fun u v => e2 ▸ (w823203 q k u v).1, this _ fun u v => by rw [map_inv, e2]; exact (w823203 q k u v).2⟩
  have : ∀ (y : (w427199 D.n ℚ)ˣ) t, (F : ℚ) • y.1 ∈ 𝒪 → ev q (w705934 p (y ^ (v817012 D.n * k))) = ev q t →
      w153377 q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : w119390 p) • t.1) := fun y t r e => w276877 (dvd_mul_right _ _) (w997441 e
    (w466087 (F := F ^ (v817012 D.n * k)) (fun d => m (q.1.2.dvd_of_dvd_pow d)) (b _ (by
      rw [Nat.cast_pow, Units.val_pow_eq_pow_val, ← smul_pow]; exact pow_mem r _))))
  have e2 : ev q (w705934 p (x ^ (v817012 D.n * k))) = ev q ((w705934 p x ^ v817012 D.n * σ) ^ k) := by rw [map_pow _ _ k, e1 q m, pow_mul, map_pow _ _ k, map_pow _ _ k]
  exact ⟨this x _ o.1 e2, this x⁻¹ _ o.2 (by rw [inv_pow, map_inv, map_inv, map_inv, e2])⟩

variable {e : w579524 D C p} {P : w300491 e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : w399838.w958190.w915899 e c) (hw : w.1 ∈ w234091 D p) (w080424 : w015127 1 w)
include h hw w080424
theorem w782240 (d : w704127 e P γ θ g N N₁) (w139606 : g.1 ∈ w234091 D p) (𝒪 : Submonoid (w427199 D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, w277309 A = (N₁ : ℚ) • o) {ι : Type}
    (s : Finset ι) (x : ι → (w427199 D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, (D.Hom D (x i).1 ∧ (minpoly ℚ (x i).1).Separable ∧ 0 < F i ∧
      ∀ j ∈ s, Commute (w705934 p (x j)) (w705934 p (x i))) ∧ (∀ η, η = θ ∨ w381933 e γ θ η → Commute (w⁻¹ * η * w) (w705934 p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : w661628 p, ¬ q.1.1 ∣ F i * F j → w153377 q 1 (g⁻¹ * (w * w705934 p ((x i ^ v817012 D.n)⁻¹ * x j ^ v817012 D.n) * w⁻¹) * g).1 ∧
        w153377 q 1 (g⁻¹ * (w * w705934 p ((x j ^ v817012 D.n)⁻¹ * x i ^ v817012 D.n) * w⁻¹) * g).1 := by
  choose! t t1 t2 w823203 M w748634 using fun i m => w620623 w110666 w597550 h3 (hx i m).1.1 (hx i m).1.2.1 (hx i m).1.2.2.1 d.hg.2.1.1 b (hx i m).2.2
  obtain ⟨T, N₂, T1, w074002⟩ := w958127 (fun i => w * t i * w⁻¹) (fun η => (η = θ ∨ w381933 e γ θ η) ∨ ∃ j ∈ s, η = w * t j * w⁻¹) s fun i m =>
    ⟨⟨M i, fun k => ((w080424.mul (w748634 i m k)).mul w080424.v308409).v376620 conj_pow.symm⟩, .inr ⟨i, m, rfl⟩, fun η a => w043961 (w823203 i m _ (a.elim
      ((hx i m).2.1 η) fun ⟨j, m', a⟩ => by
        rw [a, show w⁻¹ * (w * t j * w⁻¹) * w = t j by group]
        exact (w823203 j m' _ ((hx j m').1.2.2.2 i m)).symm))⟩
  obtain ⟨i, m768693, j, w353001, ne, r⟩ := h P γ θ g N N₁ N₂ T d w139606 (fun t m => ⟨(w074002 t m).1, fun η a => (w074002 t m).2 η (.inl a)⟩) ι s _
    (fun i m => ⟨T1 i m, K.w893178 (K.w893178 hw (t1 i m)) (coe_units_inv w ▸ (K.w690378 h3 hw).2)⟩) l
  refine ⟨i, m768693, j, w353001, ne, fun q a => ?_⟩
  have a1 := t2 i m768693 q fun b => a (b.mul_right _)
  have a2 := t2 j w353001 q fun b => a (b.mul_left _)
  have : ∀ i j, ev q (t i) = ev q (w705934 p (x i ^ v817012 D.n)) → ev q (t j) = ev q (w705934 p (x j ^ v817012 D.n)) →
      w015127 1 (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) → w153377 q 1 (g⁻¹ * (w * w705934 p ((x i ^ v817012 D.n)⁻¹ * x j ^ v817012 D.n) * w⁻¹) * g).1 :=
    fun i j a b r u v => w965767 (show ev q (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) =
      ev q (g⁻¹ * (w * w705934 p ((x i ^ v817012 D.n)⁻¹ * x j ^ v817012 D.n) * w⁻¹) * g) by simp only [map_mul, map_inv, a, b]) u v ▸ (w433190.1 r q).1 u v
  exact ⟨this i j a1 a2 (r.v376620 (by group)), this j i a2 a1 (r.v308409.v376620 (by group))⟩
theorem w023523 {b u} {W : ℕ → w473129 D.n} (bs : w053045 P b γ.1) (w456816 : θ.1 ∈ w234091 D p ∧ v035323 P (P.v475459 θ.1) ∧ Commute γ θ) (w950310 : w015127 N θ) (w573261 : w977758 u γ.1)
    (lw : ∀ M, v080436 p M → w929197 M (w342685 p (w277309 (W M).1)) w.1) (Q : w427199 D.n ℚ → Prop) (hQ : ∀ s : (w427199 D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ((minpoly ℚ s.1).Separable ∧ ∀ s' : (w427199 D.n ℚ)ˣ, D.Hom D s'.1 → Q s'.1 → Commute (w705934 p s') (w705934 p s)) ∧ ∀ η, η = θ ∨ w381933 e γ θ η → Commute (w⁻¹ * η * w) (w705934 p s)) {g : w427199 D.n ℚ} (lv : v080436 p N₁) (hg : D.Hom D g)
    (cg : w342685 p g * θ.1 = θ.1 * w342685 p g) (dg : w962158 N₁ g) (w924294 : ∃ A, w277309 (u (N₁ ^ 2)) * g = g * w277309 A) :
    Set.encard {Λ : Set (w427199 D.n ℚ) | ∃ (s : w427199 D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ w962158 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s ^ v817012 D.n * w277309 (W (N₁ ^ 2))⁻¹.1 * g * w277309 A}} ≤ ((N * p) ^ c : ℕ) := by
  obtain ⟨g, rfl⟩ := w962158.v791575 dg
  obtain ⟨A, w924294⟩ := w924294
  have w079641 : v080436 p (N₁ ^ 2) := ⟨pow_pos lv.1 2, dvd_pow lv.2.1 two_ne_zero, lv.2.2.pow_left 2⟩
  have w327731 := w318890 (p := p) dg
  replace lw := w206640.1 (lw _ w079641)
  generalize W (N₁ ^ 2) = W at lw
  let V := v665522 (Int.castRingHom ℚ) W
  have sub : ∀ x y : (w427199 D.n ℚ)ˣ, (∀ q : w661628 p, q.1.1 ∣ N₁ → w153377 q 1 ((w705934 p g)⁻¹ * (w * w705934 p (x⁻¹ * y) * w⁻¹) * w705934 p g).1) → ∀ B,
      (∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = y.1 * V⁻¹.1 * g * w277309 A) →
      ∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * w277309 A := fun x y k B ⟨d, A, a, b⟩ => by
    obtain ⟨d', A', -, a', b'⟩ := w876982 {q : w661628 p | q.1.1 ∣ N₁} one_pos (α := (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)).1) fun q m => by
      have := ((w017548 (x := w705934 p V * w⁻¹) w327731 (w206640.2 fun q => ?_) q).w078504 (k q m)).w078504 (w017548 (x := w * w705934 p V⁻¹) w327731 (w206640.2 fun q => ?_) q)
      · rw [← Units.val_mul, ← Units.val_mul, show _ * _ = w705934 p (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)) by simp only [map_mul, map_inv]; group] at this
        rwa [Nat.cast_one, norm_one]
      · have := (lw q).mul (w433190.1 w080424 q).2 (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, w.mul_inv] at this
      · have := (lw q).symm.mul (w688415 W⁻¹.1) (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, ← w439922, ← w418333, W.mul_inv, K.w086039, w410623] at this
    refine ⟨d' * d, A' * A, (Nat.coprime_of_dvd fun l hl c c' => a' ⟨⟨l, hl⟩, fun e => ?_⟩ c' c).mul_left a, ?_⟩
    · exact hp.out.coprime_iff_not_dvd.1 lv.2.2.symm (e ▸ c')
    rw [Nat.cast_one, one_smul] at b'
    rw [Nat.cast_mul, mul_smul, b, w418333, ← b', smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [← Units.val_mul]
    congr 3
    group
  refine w581521.w710869.v379607 fun s hs => not_lt.1 fun l => ?_
  have : ∀ Λ ∈ s, ∃ (x : (w427199 D.n ℚ)ˣ) (d : ℕ), D.Hom D x.1 ∧ Q x.1 ∧ d.Coprime N₁ ∧ w962158 d x.1 ∧
      Λ = {B | ∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = (x ^ v817012 D.n).1 * V⁻¹.1 * g * w277309 A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := w962158.v791575 k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 w838305 w862646 w023185 w330657 using this
  obtain ⟨i, m768693, j, w353001, ne, r⟩ := w782240 w110666 w597550 h3 h hw w080424 (g := w705934 p g) ⟨⟨b, bs⟩, w456816, w883293 _ hg.1, w327731, fun q => w796991 w327731
    (w206640.1 (w573261 _ w079641.1 w079641.2.2) q).symm (w486274 ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((w439922 _ _).symm.trans
      ((congrArg _ w924294).trans (w439922 _ _)))).trans ((w705934 p g).inv_mul_cancel_left _))) (w688415 A)), w950310.v376620 (by rw [mul_assoc, ← show w705934 p g * θ = θ * w705934 p g from Units.ext cg, inv_mul_cancel_left])⟩
    (K.w803180 (w356084 hg dg.1 (dg.2.2.imp fun _ a => a.elim fun _ => And.left) (coe_units_inv g ▸ dg.2.2.elim fun _ a => a.imp fun _ => And.right))) (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, w693582 N₁ A⟩) s x F (fun i m =>
      let ⟨w085608, _, A, B, a, b⟩ := w023185 i m; let k := hQ _ (x1 i m) (w838305 i m)
      ⟨⟨x1 i m, k.1.1, w085608, fun j m' => k.1.2 _ (x1 j m') (w838305 j m')⟩, k.2, ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : w661628 p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((w862646 i m768693).mul_left (w862646 j w353001)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((w330657 i m768693).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (w330657 j w353001).symm))

end
theorem w119533 (w110666 : E.w416950) (aut : w851932.w851079) (w401430 : w700457) (w480758 : w216203) : w399838.w958190.w301010 := fun D C p hp e h3 w905775 c1 c2 w915672 w597550 w361913 grp red w179563 w857745
    P b γ u t θ N W w 𝔱 V x bs mk w573261 cN w456816 w595534 lw ⟨wK, ⟨x₀, w382937⟩, tg⟩ hx tV hw c' hc => by
  have ga := grp.2.1
  obtain ⟨r1, r2, -⟩ := red
  replace w857745 := w857745.2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (w857745 _ wK.1).1.1
  have w637697 := (w857745 _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := w637697.1
  obtain ⟨θ, rfl⟩ := w962158.v791575 (w739145 w456816.1)
  simp only [w878625, ← coe_units_inv, inv_inv] at wK tg
  have w080424 : w015127 1 w := (w475503 wK).v308409
  have w661122 : w954675 D.L w.1 := w954675.v308409 (w857745 _ wK.1).1.2 w.inv_mul
  have w289069 : Commute γ (w705934 p θ) := Units.ext (w876351 w456816.2.1 w637697 (w040802 hp.out h3 w573261 (w401430 D C _ _ _ mk t w595534)))
  have w364621 : Commute w (w705934 p θ) := Units.ext (w876351 w456816.2.1 ⟨w.isUnit, w661122⟩ (by
    have := w839284 hp.out h3 (Φ := 1) (z := w684624 t) (a := w.1 - 1) fun M l => ⟨w277309 (W M).1 - 1, w206640.2 fun q => by
      rw [w391579, w410623, sub_sub_sub_cancel_right]; exact w206640.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (v286093.w680328 _ _).symm.trans (congrArg w684624 (hw M l).1)⟩
    rwa [w410623, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have w596470 := K.w803180 (p := p) w456816.1
  have fx : ∀ η, w381933 e γ (w705934 p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ w929975 p z = w929975 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  have w289551 : w.1 ∈ w234091 D p := by simpa only [← coe_units_inv, inv_inv] using (K.w690378 h3 wK.1).2
  have dt := fun s : (w427199 D.n ℚ)ˣ => ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero
  refine And.symm ⟨⟨hx, fun z m => by_contra fun k => ?_, hw, trivial⟩, mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _),
    fun N₁ g lv hg gt dg w924294 => (w023523 w110666 w597550 h3 (θ := w705934 p θ) w361913 w289551 w080424 bs ⟨w596470, ?_, w289069⟩
    (w318890 (w739145 w456816.1)) w573261 (fun M l => lw M l.1 l.2.2) _ (fun s a b => ⟨⟨(aut D x₀ w382937.1.1 _ a.1 (dt s) (w578470 w382937.1.2.2 b)).2.1,
      fun s' a' b' => let ⟨_, m, k⟩ := w480758 D 𝔱 x₀ s w382937 ⟨a, dt s, b⟩
        Units.ext (w876351 k ⟨(w705934 p s').isUnit, w883293 (w626589 p) a'.1⟩ ((w847931 _ _).trans (congrArg _ (b' _ m))))⟩, fun η c => ?_⟩) lv hg (w876351 w456816.2.1
      ⟨(w962158.v791575 dg).map (w626589 p).mapMatrix, w883293 (w626589 p) hg.1⟩ (by rw [w847931, gt])) dg w924294).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos w456816.1.1 hp.out.pos) hc))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (w342685 p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine w839284 hp.out h3 fun M l => ⟨w277309 (W M)⁻¹.1, w206640.2 fun q => K.w291191 (w206640.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (w705934 p (v665522 (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (w688415 _) (w433190.1 w080424 q).2, ?_⟩
      have i : ∀ v, w277309 (W M)⁻¹.1 *ᵥ w277309 (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← w418333, Units.inv_mul, K.w086039, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((w277309 (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show w277309 (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, w847931, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (w651213 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * w342685 p θ, P.E * w933418.v083616 θ⁻¹.1⟩ (.inr ⟨N, cN, θ, w456816.1, (w191457 w456816 w595534).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← w728465, θ.inv_mul, w501138, Matrix.mul_one]⟩)).v761929 _
  obtain ⟨t₀, m, k⟩ := w480758 D 𝔱 x₀ s w382937 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (w876351 k ⟨Units.isUnit _, ((w661122.v308409 w.mul_inv).mul (w857745 _ (c.elim (· ▸ w596470) (ga ·.1))).1.2).mul w661122⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (w705934 p θ ^ w915672) ⟨(w857745 _ w596470).2, w289069.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(w364621.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, w364621.inv_mul_cancel]
  exact (w847931 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (w456816.2.2 1 one_pos).2 _).2 (((w456816.2.2 _ w179563).2 _).1 (w651213 ((w847931 _ _).symm.trans this)))))

end w581521.w380013.w710869
