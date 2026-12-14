import P.M35471

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w710869
open Matrix w063846
open L (w954675)
open w692049 (v080436 w277309 w962158)
theorem w959847 {G : Type} [Group G] {t x : G} (c : Commute x t) (g A B : G) :
    B * (((t * g)⁻¹ * (A * B))⁻¹ * (g⁻¹ * x * g) * ((t * g)⁻¹ * (A * B))) * B⁻¹ = A⁻¹ * x * A := by
  conv_rhs => rw [← c.symm.mul_inv_cancel]
  group
theorem w121477 {G : Type} [Group G] {t x : G} (c : Commute x t) (g s y : G) :
    g⁻¹ * (s * x) * g * (g⁻¹ * (t * y) * g) = g⁻¹ * (s * t * (x * y)) * g := by
  rw [mul_assoc s t, ← mul_assoc t, ← c.eq]; group
theorem w320785 {ι β : Type} {A : Set ι} {S : Set β} (R : ι → β → Prop) (h : ∀ i ∈ A, ∃ η ∈ S, R i η)
    (u : ∀ i ∈ A, ∀ j ∈ A, ∀ η, R i η → R j η → i = j) : A.encard ≤ S.encard := by
  choose f a b using h
  exact Function.Embedding.encard_le ⟨fun i => ⟨f i i.2, a _ _⟩, fun i j e => Subtype.ext (u _ i.2 _ j.2 _ (b _ _) 
    ((show f i i.2 = f j j.2 from congrArg Subtype.val e) ▸ b j j.2))⟩
variable {D : w063846} {C : D.v410370} {p : ℕ} [hp : Fact p.Prime] (e : w579524 D C p)
def w381933 (γ θ η : U D.n p) : Prop := η.1 ∈ e.w611110 ∧ Commute η γ ∧ Commute η θ
structure w704127 (P : w300491 e) (γ θ g : U D.n p) (N N₁ : ℕ) : Prop where
  bs : ∃ b, w053045 P b γ.1
  w456816 : θ.1 ∈ w234091 D p ∧ v035323 P (P.v475459 θ.1) ∧ Commute γ θ
  hg : w954675 D.L g.1 ∧ w015127 N₁ g ∧ (∀ q, w153377 q 1 (g⁻¹ * γ * g).1) ∧ w015127 N (g⁻¹ * θ * g)
def w915899 (c : ℕ) : Prop := ∀ P γ θ g N N₁ (T : Subgroup (U D.n p)), w704127 e P γ θ g N N₁ →
  (∀ t ∈ T, w954675 D.L t.1 ∧ w015127 N₁ t ∧ ∀ η, η = θ ∨ w381933 e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ w015127 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
theorem w475503 {k : U D.n p} (h : k.1 ∈ w784683 D p 3) : w015127 1 k := w433190.2 fun q => coe_units_inv k ▸ w367226 h q
omit hp in
theorem w361913 (grp : w993993) (red : w883958) (rat : w275580) (w546767 : w776868) (w048175 : w766569) (gen : w299519) : w632955 fun e c => w915899 e c := fun D C g₀ w996693 => by
  obtain ⟨N₀, 𝒮, n0, gen⟩ := gen D
  obtain ⟨c1, -, grp⟩ := grp D C g₀ w996693
  obtain ⟨c2, -, red⟩ := red D C g₀ w996693
  obtain ⟨w915672, -, rat⟩ := rat D C g₀ w996693
  obtain ⟨w905775, -, w546767⟩ := w546767 (N₀ * 1 * N₀) D C g₀ w996693
  obtain ⟨w383179, -, w048175⟩ := w048175 D C g₀ w996693
  refine ⟨c1 + c2 + w915672 + 2 * w905775 + w383179 + 𝒮.card + 3 * N₀ ^ 4 + 3 * N₀ ^ 2 + 3, by omega,
    fun p hp e eg hc P γ θ g N N₁ T ⟨⟨b, bs⟩, w456816, hg⟩ hT ι s t ht l => by_contra fun no => ?_⟩
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, w015127 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp p e eg (by omega)
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => ((red p e eg (by omega)).2.1 P Q).2
  have w812428 := w880289 hp.out hg.2.1 (w475503 bs.2.2.2.1) hg.2.2.1
  have w275626 : w381933 e γ θ γ := ⟨w892388 bs.2.2.2.1, .refl _, w456816.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | w381933 e γ θ η ∧ v035323 P (P.v475459 η.1) ∧ ∃ t ∈ T, w015127 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (w734951 (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').v376620 (w121477 ((hT _ c').2.2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (w560685 (P := P)).symm ▸ (r2 _ _ w456816.2.1).2.1 _ (.inl (r2 _ _ w456816.2.1).1), 1, T.one_mem,
        (w812428.pow 0).v376620 (by group)⟩ }
  have hS := w048175 p e eg (by omega) P b γ (S.map (Units.coeHom _)) (N₁ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).2.1.v308409.mul ((hg.2.1.mul d).mul hg.2.1.v308409)).v376620 (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have : ∀ i ∈ s, ∃ B ∈ 𝒮, ∃ A : U D.n p, A.1 ∈ w234091 D p ∧ ∀ B' : (w427199 D.n ℚ)ˣ, B'.1 = B → w015127 1 ((t i * g)⁻¹ * (A * w705934 p B')) := fun i m => by
    obtain ⟨B, a, d, α, k, h⟩ := gen p _ (t i * g).1 hp.out ⟨Units.isUnit _, (hT _ (ht i m)).1.mul hg.1⟩ ((hT _ (ht i m)).2.1.mul hg.2.1)
    refine ⟨B, a, ⟨_, _, K.w735497 k, K.w753809 k⟩, K.w803180 k, ?_⟩
    rintro B rfl
    rwa [← coe_units_inv, w439922] at h
  choose! f f1 A a1 a2 using this
  have := w581521.w710869.v255836 s (fun i j => ∃ η ∈ S, w015127 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g))
    (B := 𝒮.card * (3 * N₀ ^ 2 * (N₀ * N * N₀) * p) ^ w905775) (fun s' w833695 l => ?_) fun j _ =>
    ⟨(w320785 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.v308409).v376620 (by group))).trans hS,
      (w320785 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.v308409.mul d).v376620 (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have w838305 : 3 * N₀ ^ 2 * (N₀ * N * N₀) * p ≤ N * p * (N * p) := by
      rw [show 3 * N₀ ^ 2 * (N₀ * N * N₀) * p = 3 * N₀ ^ 4 * (N * p) by ring]; exact Nat.mul_le_mul_right _ (by omega)
    have w862646 : 2 * p ^ w383179 + 1 ≤ N * p * (N * p) ^ w383179 := (show _ ≤ 3 * p ^ w383179 by have := pow_pos hp.out.pos w383179; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    refine l.not_ge (this.trans ((Nat.mul_le_mul (Nat.mul_le_mul (show _ ≤ N * p by omega) (Nat.pow_le_pow_left w838305 _)) w862646).trans ?_))
    generalize N * p = X at *
    exact (show _ = X ^ (2 * w905775 + w383179 + 2) by ring).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨B, m, l⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun i m => f1 i (w833695 m)) l
  obtain ⟨B, rfl⟩ := w962158.v791575 (n0 B m)
  have w187344 := w318890 (p := p) (n0 _ m)
  have k := fun i (m : i ∈ s'.filter (f · = B.1)) => a2 i (w833695 (Finset.mem_filter.1 m).1) B (Finset.mem_filter.1 m).2.symm
  have w568198 := fun i (m : i ∈ s'.filter (f · = B.1)) => ht i (w833695 (Finset.mem_filter.1 m).1)
  have key : ∀ i ∈ s'.filter (f · = B.1), ∀ x M, Commute x (t i) → w015127 M (g⁻¹ * x * g) → w541669 (N₀ * M * N₀) ((A i).1⁻¹ * x.1 * (A i).1) :=
    fun i m x M c d => coe_units_inv (A i) ▸ ((w187344.mul (((k i m).v308409.mul d).mul (k i m))).mul w187344.v308409).v376620 (w959847 c _ _ _)
  obtain ⟨i, m768693, j, w353001, ne, κ, w753216, h⟩ := w546767 p e eg (by omega) _ _ γ θ ι _ (fun _ => P) (fun i => (A i).1)
    ⟨mul_pos three_pos (pow_pos w187344.1 2), dvd_mul_right _ _, (Nat.coprime_of_lt_prime (mul_pos three_pos (pow_pos w187344.1 2)).ne' (by omega) hp.out).symm⟩
    l w456816.1 fun i m => ⟨(rat p e eg (by omega) P b γ bs).1, w456816.2.1, a1 i (w833695 (Finset.mem_filter.1 m).1), fun n =>
      key i m (γ ^ n) 1 (((hT _ (w568198 i m)).2.2 _ (.inr w275626)).pow_left n) ((w812428.pow n).v376620 (v100079 _ _ _)),
      key i m θ N ((hT _ (w568198 i m)).2.2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, w316975, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ w753216
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h w316975
  have c : ∀ x : U D.n p, x.1 ∈ w784683 D p (3 * N₀ ^ 2) → ∀ q, w153377 q 1 ((w705934 p B)⁻¹ * x * w705934 p B).1 := fun x m =>
    w017548 w187344 (w206640.2 fun q => (w206640.1 m.2.1 q).mono (w631263 q (dvd_mul_left _ _)))
  have d : w015127 1 (g⁻¹ * ((t i)⁻¹ * (A i * κ * (A j)⁻¹) * t j) * g) := (((k i m768693).mul (w433190.2 fun q => ⟨c κ w753216 q,
    (by group : (w705934 p B)⁻¹ * κ⁻¹ * w705934 p B = ((w705934 p B)⁻¹ * κ * w705934 p B)⁻¹) ▸ c _ w316975 q⟩)).mul (k j w353001).v308409).v376620 (by group)
  have z : w381933 e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, (Finset.mem_filter.1 m768693).1, j, (Finset.mem_filter.1 w353001).1, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _,
    T.mul_mem (T.inv_mem (w568198 i m768693)) (w568198 j w353001), d.v376620 (by rw [mul_assoc (t i)⁻¹, ((hT _ (w568198 j w353001)).2.2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

omit hp
variable {n : ℕ} {x y : U n p} {q : w661628 p}
def ev (q : w661628 p) : U n p →* (w427199 n ℚ_[q.1.1])ˣ := v665522 (Pi.evalRingHom (fun q : w661628 p => ℚ_[q.1.1]) q)
theorem w965767 (h : ev q x = ev q y) (i j) : x.1 i j q = y.1 i j q := congrArg (·.1 i j) h
theorem w997441 {N : ℕ} (h : ev q x = ev q y) (c : w153377 q 1 ((N : w119390 p) • x.1)) : w153377 q 1 ((N : w119390 p) • y.1) := fun i j =>
  (congrArg (‖(N : ℚ_[q.1.1]) * ·‖) (w965767 h i j)).symm.trans_le (c i j)
theorem w231635 {κ κ' : Type} {a b : Matrix κ κ' (w119390 p)} (h : ∀ q, a.map (Pi.evalRingHom (fun q : w661628 p => ℚ_[q.1.1]) q) =
    b.map (Pi.evalRingHom (fun q : w661628 p => ℚ_[q.1.1]) q)) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem v569708 (f : ∀ q : w661628 p, (w427199 n ℚ_[q.1.1])ˣ) : ∃ t : U n p, ∀ q, ev q t = f q :=
  have : (of fun i j q => (f q).1 i j : w427199 n (w119390 p)) * (of fun i j q => (f q)⁻¹.1 i j : w427199 n (w119390 p)) = 1 := w231635 fun q =>
    Matrix.map_mul.trans ((f q).mul_inv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => Units.ext rfl⟩
theorem w203743 {Λ : w148367 n} (h : ∀ q, w954675 Λ (ev q x).1) : w954675 Λ x.1 := R.w174673.2 (w231635 fun q => by
  rw [Matrix.map_mul, Matrix.map_mul]; exact R.w174673.1 (h q))
theorem w466087 {N F : ℕ} {s : w427199 n ℚ} (a : ¬ q.1.1 ∣ F) (h : ∃ A, w277309 A = (N : ℚ) • (F : ℚ) • s) : w153377 q 1 ((N : w119390 p) • w342685 p s) := by
  have := w270846 (q := q) h
  rwa [w556455, smul_comm, ← mul_one (1 : ℝ), ← congrArg (· * 1) (Padic.norm_natCast_eq_one_iff.2 ((q.1.2.coprime_iff_not_dvd).2 a)),
    w783424 (Nat.pos_of_ne_zero fun e : F = 0 => a (e ▸ dvd_zero _))] at this
include hp
variable {e} {P : w300491 e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : w915899 e c) (hw : w954675 D.L w.1) (w080424 : w015127 1 w)
include h hw w080424
theorem w909882 (d : w704127 e P γ θ g N N₁) (𝒪 : Submonoid (w427199 D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, w277309 A = (N₁ : ℚ) • o) {ι : Type} (s : Finset ι)
    (x : ι → (w427199 D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, w954675 D.L (x i).1 ∧ (∀ η, η = θ ∨ w381933 e γ θ η → Commute (w⁻¹ * η * w) (w705934 p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : w661628 p, ¬ q.1.1 ∣ F i * F j → w153377 q 1 (g⁻¹ * (w * w705934 p ((x i)⁻¹ * x j) * w⁻¹) * g).1 ∧
        w153377 q 1 (g⁻¹ * (w * w705934 p ((x j)⁻¹ * x i) * w⁻¹) * g).1 := by
  classical
  let φ := (MulAut.conj w).toMonoidHom.comp (w705934 p)
  let T : w661628 p → Subgroup (w427199 D.n ℚ)ˣ := fun q =>
    { carrier := {s | w954675 D.L s.1 ∧ (∀ η, η = θ ∨ w381933 e γ θ η → Commute (w⁻¹ * η * w) (w705934 p s)) ∧
        ∃ F : ℕ, ¬ q.1.1 ∣ F ∧ (F : ℚ) • s.1 ∈ 𝒪 ∧ (F : ℚ) • s⁻¹.1 ∈ 𝒪}
      mul_mem' := fun ⟨a, b, F, c, d⟩ ⟨a', b', F', c', d'⟩ => ⟨a.mul a', fun η m => map_mul (w705934 p) _ _ ▸ (b η m).mul_right (b' η m),
        F * F', q.1.2.not_dvd_mul c c', by rw [Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d.1 d'.1, by
          rw [_root_.mul_inv_rev, mul_comm F, Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d'.2 d.2⟩
      one_mem' := ⟨fun _ => by simp, fun η m => map_one (w705934 p) ▸ .one_right _, 1, q.1.2.not_dvd_one, by simp [one_mem]⟩
      inv_mem' := fun ⟨a, b, F, c, d⟩ => ⟨a.v308409 (Units.mul_inv _), fun η m => map_inv (w705934 p) _ ▸ (b η m).inv_right, F, c, d.symm⟩ }
  choose t ht using fun i => v569708 fun q : w661628 p => ev q (φ (if q.1.1 ∣ F i then 1 else x i))
  have k : ∀ q, ∀ s ∈ T q, ∀ t, ev q (φ s) = ev q t → w153377 q 1 ((N₁ : w119390 p) • t.1) := fun q s ⟨_, _, F, a, o, _⟩ t e => w997441 e (by
    have := ((w433190.1 w080424 q).1.w078504 (w466087 a (b _ o))).w078504 (w433190.1 w080424 q).2
    rwa [mul_smul_comm, smul_mul_assoc] at this)
  obtain ⟨i, m768693, j, w353001, ne, r⟩ := h P γ θ g N N₁ (⨅ q, ((T q).map ((ev q).comp φ)).comap (ev q)) d (fun t m => by
    choose s m e using Subgroup.mem_iInf.1 m
    refine ⟨w203743 fun q => e q ▸ w883293 _ ((hw.mul (w883293 _ (m q).1)).mul (hw.v308409 w.mul_inv)), v779951.2 ⟨d.hg.2.1.1, fun q => ⟨k q _ (m q) _ (e q),
      k q _ ((T q).inv_mem (m q)) _ (by rw [map_inv, map_inv, map_inv]; exact congrArg _ (e q))⟩⟩, fun η a => Units.ext (w231635 fun q =>
        congrArg Units.val (show ev q _ = ev q _ from ?_))⟩
    have := (((m q).2.1 η a).map (MulAut.conj w)).map (ev q)
    rw [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
    rw [map_mul, map_mul, ← e q]
    exact this) ι s t (fun i m => Subgroup.mem_iInf.2 fun q => ⟨_, by
      split_ifs with a; exacts [one_mem _, ⟨(hx i m).1, (hx i m).2.1, _, a, (hx i m).2.2⟩], (ht i q).symm⟩) l
  refine ⟨i, m768693, j, w353001, ne, fun q a => ?_⟩
  have a1 := ht i q
  have a2 := ht j q
  rw [if_neg fun b => a (b.mul_right _)] at a1
  rw [if_neg fun b => a (b.mul_left _)] at a2
  have : ∀ i j, ev q (t i) = ev q (φ (x i)) → ev q (t j) = ev q (φ (x j)) → w015127 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) →
      w153377 q 1 (g⁻¹ * φ ((x i)⁻¹ * x j) * g).1 := fun i j a b r u v =>
    w965767 (show ev q (g⁻¹ * ((t i)⁻¹ * t j) * g) = ev q (g⁻¹ * φ ((x i)⁻¹ * x j) * g) by simp only [map_mul, map_inv, a, b]) u v ▸
      (w433190.1 r q).1 u v
  exact ⟨this i j a1 a2 r, this j i a2 a1 (r.v308409.v376620 (by group))⟩
theorem w059429 {b u} {W : ℕ → w473129 D.n} (bs : w053045 P b γ.1) (w456816 : θ.1 ∈ w234091 D p ∧ v035323 P (P.v475459 θ.1) ∧ Commute γ θ) (w950310 : w015127 N θ) (w573261 : w977758 u γ.1)
    (lw : ∀ M, v080436 p M → w929197 M (w342685 p (w277309 (W M).1)) w.1) (Q : w427199 D.n ℚ → Prop) (hQ : ∀ s : (w427199 D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ∀ η, η = θ ∨ w381933 e γ θ η → Commute (w⁻¹ * η * w) (w705934 p s)) {g : w427199 D.n ℚ} (lv : v080436 p N₁) (hg : D.Hom D g)
    (cg : w342685 p g * θ.1 = θ.1 * w342685 p g) (dg : w962158 N₁ g) (w924294 : ∃ A, w277309 (u (N₁ ^ 2)) * g = g * w277309 A) :
    Set.encard {Λ : Set (w427199 D.n ℚ) | ∃ (s : w427199 D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ w962158 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s * w277309 (W (N₁ ^ 2))⁻¹.1 * g * w277309 A}} ≤ ((N * p) ^ c : ℕ) := by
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
      Λ = {B | ∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * w277309 A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := w962158.v791575 k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 w838305 w862646 w023185 w330657 using this
  obtain ⟨i, m768693, j, w353001, ne, r⟩ := w909882 h hw w080424 (g := w705934 p g) ⟨⟨b, bs⟩, w456816, w883293 _ hg.1, w327731, fun q => w796991 w327731
    (w206640.1 (w573261 _ w079641.1 w079641.2.2) q).symm (w486274 ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((w439922 _ _).symm.trans
      ((congrArg _ w924294).trans (w439922 _ _)))).trans ((w705934 p g).inv_mul_cancel_left _))) (w688415 A)), w950310.v376620 (by rw [mul_assoc, ← show w705934 p g * θ = θ * w705934 p g from Units.ext cg, inv_mul_cancel_left])⟩
    (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, w693582 N₁ A⟩) s x F (fun i m =>
      let ⟨_, _, A, B, a, b⟩ := w023185 i m; ⟨(x1 i m).1, hQ _ (x1 i m) (w838305 i m), ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : w661628 p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((w862646 i m768693).mul_left (w862646 j w353001)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((w330657 i m768693).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (w330657 j w353001).symm))

end w581521.w380013.w710869
