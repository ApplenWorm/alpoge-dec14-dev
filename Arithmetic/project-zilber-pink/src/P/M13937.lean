import P.M03104
import P.M22643

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w662836
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open w476069.v011509 (w150603 v157470)
open w933418 (w940399 v159054 v083616 Over w846758 w277309)
variable {p : ℕ} (v : w933418.v921748 p)
theorem w643039 {z : ℤ} (c : IsCoprime z p) : ∃ w ∈ v.V, w * z = 1 := by
  obtain ⟨r, s, t⟩ := c.map (Int.castRingHom v.V)
  obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
    v.lt.ne (by simpa using (v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
  exact ⟨w, w.2, by simpa using congrArg v.V.subtype q⟩
theorem v885041 {w : ℂ} (h : w ∈ v.V) : w * p ≠ 1 := fun q => by
  have := congrArg v.V.valuation q
  rw [map_mul, map_one] at this
  exact ((mul_le_of_le_one_left' ((v.V.valuation_le_one_iff w).2 h)).trans_lt v.lt).ne this
theorem w837645 {x : ℚ} (h : (x : ℂ) ∈ v.V) : ¬ p ∣ x.den := fun ⟨r, e⟩ => by
  obtain ⟨w, m, q⟩ := w643039 v (z := x.num) (Int.isCoprime_iff_gcd_eq_one.2 (Nat.Coprime.coprime_dvd_right ⟨r, e⟩ x.reduced))
  have : (x.num : ℂ) = x * (p * r) := by
    have := x.mul_den_eq_num
    rw [e] at this
    exact_mod_cast this.symm
  exact v885041 v (mul_mem (mul_mem m h) (natCast_mem _ r)) (by rw [← q, this]; ring)
theorem w144888 {F : Type} [Field F] (f : F →+* ℂ) (d : ℕ) (c : d.Coprime p) : IsUnit (d : (v.V.comap f).toSubring) := by
  obtain ⟨w, m, q⟩ := w643039 v (Nat.isCoprime_iff_coprime.2 c)
  rw [Int.cast_natCast, ← map_natCast f] at q
  exact IsUnit.of_mul_eq_one ⟨(d : F)⁻¹, show f _ ∈ v.V by rwa [map_inv₀, inv_eq_of_mul_eq_one_left q]⟩
    (Subtype.ext (by simpa using mul_inv_cancel₀ (a := (d : F)) fun z => by simp [z] at q))
variable {D : w063846} {𝒞 : D.v410370} {α α' β : w427199 D.n ℚ} {d j N : ℕ}
theorem w462474 (h : w940399 D D d α) : w231743 v.V ((d : ℂ) • v083616 α) := fun a b => by
  obtain ⟨Z, z⟩ := (w991203.1 h).2.2.2.2.1
  have z' : (Z a b : ℂ) = d * α a b := by exact_mod_cast (congrFun₂ z a b : (Z a b : ℚ) = d * α a b)
  exact (z' ▸ intCast_mem v.V (Z a b) : (d : ℂ) * α a b ∈ v.V)
theorem w810347 : v747052 D p α → w231743 v.V (v083616 α) := fun ⟨d, c, h⟩ => by
  obtain ⟨w, m, q⟩ := w643039 v (Nat.isCoprime_iff_coprime.2 c)
  have := (w462474 v h).smul m
  rwa [smul_smul, ← Int.cast_natCast, q, one_smul] at this
theorem w116634 : v747052 D p α → v747052 D p α⁻¹ := fun ⟨d, c, h⟩ => ⟨d, c, w991288 h⟩
theorem w808056 : v747052 D p α → v747052 D p β → v747052 D p (α * β) := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.mul_left c', w138600 h h'⟩
theorem w785371 {γ} (h : γ ∈ D.w499190 N) : v747052 D p (w430843 γ) := ⟨1, Nat.coprime_one_left p, w316940 h⟩
variable [Fact p.Prime]
theorem v918797 (j : ℕ) : (p : ℂ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 v387606.ne_zero)
theorem w356084 (h : w940399 D D d α) (k : w342685 p α ∈ w784683 D p 3) (u : w231743 v.V (((p ^ j : ℕ) : ℂ) • v083616 α)) (u' : w231743 v.V (((p ^ j : ℕ) : ℂ) • v083616 α⁻¹)) :
    w940399 D D (p ^ j) α := by
  have t : ∀ α : w427199 D.n ℚ, (∀ q, w153377 q 1 (w342685 p α)) → w231743 v.V (((p ^ j : ℕ) : ℂ) • v083616 α) → ∃ A, w277309 A = ((p ^ j : ℕ) : ℚ) • α := fun α i u =>
    w912447.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · exact w837645 v (by simpa using u a b) (z ▸ ld)
      · refine w454609 (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
        rw [Rat.cast_mul, Rat.cast_natCast, norm_mul]
        exact mul_le_one₀ (w968726 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, a, b, c, -⟩ := w991203.1 h
  exact w991203.2 ⟨pow_pos v387606.pos _, a, b, c, t _ (fun _ => w367226 k) u, t _ (fun q => w803080 (p := p) h ▸ w396064.1 k.2.2 q) u'⟩

variable (e : w579524 D 𝒞 p)
abbrev w507647 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
def w042989 : Subfield ℂ := e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)
variable {e} {g g' : w427199 e.s.N ℂ} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {S : Matrix (Fin D.n) (Fin e.s.N) e.W}
theorem w950355 (h : w940399 D D d α) (o : w846758 e.w D α) : w846758 e.w D α⁻¹ := fun x c => by
  have := o _ (w416793 (w991288 h) c)
  rwa [mulVec_mulVec, w233892 h, one_mulVec, Iff.comm] at this
theorem w528617 {a b : Type} (x : Matrix a b e.W) : w231743 e.w.V (w364621 e x) := fun _ _ => (e.ι _).2
theorem w663732 {a b : Type} {x y : Matrix a b e.W} (h : w364621 e x = w364621 e y) : x = y :=
  Matrix.ext fun i j => w671525 _ (Subtype.ext (congrFun₂ h i j))
theorem w243675 : w364621 e (1 : w397618 e) = 1 := map_one (w507647 e).mapMatrix
theorem w803715 (x : w397618 e) (j : ℕ) : w364621 e (x ^ j) = w364621 e x ^ j := map_pow (w507647 e).mapMatrix x j
theorem w466218 (x : Fin e.s.N → e.W) : w364621 e (diagonal x) = diagonal fun i => w507647 e (x i) := diagonal_map (map_zero (w507647 e))
theorem w714016 {a b : Type} (x : Matrix a b e.W) (j : ℕ) : w364621 e ((p : e.W) ^ j • x) = (p : ℂ) ^ j • w364621 e x := Matrix.ext fun _ _ =>
  (map_mul (w507647 e) _ _).trans (by rw [map_pow, map_natCast]; rfl)
theorem w092969 {b : Type} {E : Matrix _ b ℂ} {k : w397618 e} (u : IsUnit k) : w287700 e.w.V E (w364621 e k * E) := w501240 (f := w507647 e) (fun _ => (e.ι _).2) u
theorem toW (h : ∀ i j, g i j ∈ w042989 e) (u : w231743 e.w.V g) : ∃ G : w397618 e, w364621 e G = g ∧ G.map e.w836620 = G :=
  ⟨of fun i j => ⟨⟨g i j, (h i j).1⟩, u i j⟩, rfl, Matrix.ext fun i j => Subtype.ext (Subtype.ext ((e.hK.1 _).trans (h i j).2))⟩
theorem w920545 {Γ Γ' : w397618 e} (h : L.w954675 e.H.L g) (i : g * g' = 1) (s : g ∈ w476069.w681938 e.H ℂ (w476069.w095070 ⊤ e.μ)) (a : w364621 e Γ = (p : ℂ) ^ N • g)
    (b : w364621 e Γ' = (p : ℂ) ^ N • g') : w938593 p e.H (w476069.w095070 ⊤ e.μ) N Γ := by
  refine ⟨fun x => w663732 ?_, ⟨Γ', w663732 ?_⟩, fun i j z => by_contra fun c => z (w671525 _ (Subtype.ext ?_))⟩
  · have k : ∀ x, w364621 e (ad e.H.L _ x) = _ := fun x => (w600122 (w507647 e) x).symm
    rw [w714016, w014189, w014189, k, k, ← w045393, show Γ.map (w507647 e) = _ from a, a, smul_mulVec, L.w758509, smul_mul_assoc, h,
      smul_mul_assoc, mul_smul_comm]
  · rw [w014189, a, b, w714016, w243675, smul_mul_smul_comm, i, ← pow_add, two_mul]
  · exact (congrFun₂ a i j).trans (by rw [Matrix.smul_apply, s i j c, smul_zero, map_zero]; rfl)
theorem w389279 {u u'} {a b : Fin e.s.N → ℕ} (h : w231743 e.w.V ((p : ℂ) • g))
    (k : g * w364621 e (w150603 e.H u * diagonal fun i => (p : e.W) ^ a i) = w364621 e (w150603 e.H u' * diagonal fun i => (p : e.W) ^ b i)) (i) :
    a i ≤ b i + 1 := not_lt.1 fun l => by
  obtain ⟨r, q⟩ := Nat.exists_eq_add_of_lt l
  have := congrFun₂ k i i
  simp only [w150603, diagonal_mul_diagonal, w466218, mul_diagonal, diagonal_apply_eq, map_mul, map_pow, map_natCast, q] at this
  have z := congrArg (w507647 e) (v157470 u' (e.H.wt i)).mul_inv
  rw [map_mul, map_one] at z
  refine v885041 e.w (mul_mem (mul_mem (h i i) (e.ι (v157470 u (e.H.wt i) * (v157470 u' (e.H.wt i))⁻¹.1)).2) (pow_mem (natCast_mem _ p) r))
    (mul_left_cancel₀ (v918797 (p := p) (b i)) ?_)
  change _ * (p * g i i * w507647 e _ * _ * _) = _
  rw [map_mul]
  linear_combination w507647 e (v157470 u' (e.H.wt i))⁻¹.1 * this + p ^ b i * z
theorem w561172 (w : w590302 p e.W) (w271445 : 0 < j) (i : g' * g = 1) {ν} (b : ∀ i, |e.H.wt i ⬝ᵥ ν| ≤ 1) (u)
    (h : w231743 e.w.V (g * w364621 e (w150603 e.H u * w237790 p e.H ν e.W) ^ j * g')) : w231743 e.w.V (g * w071842 ℂ e.H ν 1 * g') := by
  rw [← w803715, w150603, w237790, diagonal_mul_diagonal, diagonal_pow, w466218] at h
  refine proj (u := h) i (fun _ => (e.ι _).2) _ fun i k a a' => ?_
  have := abs_le.1 (b k)
  obtain ⟨c, q⟩ := (w324479 w.2 ((v157470 u (e.H.wt i)).isUnit.pow j).neg (b := (v157470 u (e.H.wt k) * p ^ (1 - e.H.wt k ⬝ᵥ ν).toNat) ^ j -
    v157470 u (e.H.wt i) ^ j) (by
      rw [sub_neg_eq_add, sub_add_cancel]
      exact dvd_pow ((dvd_pow_self _ (by omega)).mul_left _) w271445.ne')).exists_left_inv
  exact ⟨w507647 e c, (e.ι c).2, by
    change _ * (w507647 e _ - w507647 e _) = 1
    rw [← map_sub, ← map_mul, ← map_one (w507647 e), ← q]; simp [a]⟩

variable (F S) in
def v104270 (α : w427199 D.n ℚ) : w427199 e.s.N ℂ := w364621 e F * v083616 α * w364621 e S
theorem w119543 (h : w940399 D D d α) : w231743 e.w.V ((d : ℂ) • v104270 F S α) := by
  rw [v104270, ← Matrix.smul_mul, ← Matrix.mul_smul]; exact ((w528617 F).mul (w462474 _ h)).mul (w528617 S)
variable (hS : F * S = 1 ∧ ∀ d α, w940399 D D d α → Commute (v083616 α) (w364621 e (S * F)))
include hS
theorem v208596 : w364621 e F * w364621 e S = 1 := by rw [← w014189, hS.1, w243675]
theorem w150225 (h : g * w364621 e F = g' * w364621 e F) : g = g' := by
  simpa only [Matrix.mul_assoc, v208596 hS, mul_one] using congrArg (· * w364621 e S) h
theorem w937087 (h : w940399 D D d α) : v104270 F S α * w364621 e F = w364621 e F * v083616 α := by
  rw [v104270, Matrix.mul_assoc, Matrix.mul_assoc, ← w014189, hS.2 d α h, w014189, ← Matrix.mul_assoc, ← Matrix.mul_assoc, v208596 hS, Matrix.one_mul]
theorem w597744 (h : w940399 D D d α) : v104270 F S α * v104270 F S β = v104270 F S (α * β) := by
  rw [v104270.eq_1 F S β, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w937087 hS h, v104270, w728465, Matrix.mul_assoc _ (v083616 α)]
theorem w431910 (h : w940399 D D d α) : v104270 F S α * v104270 F S α⁻¹ = 1 := by rw [w597744 hS h, w518282 h, v104270, w501138, Matrix.mul_one, v208596 hS]
variable (f : w862183 e F)
include f
theorem w652643 (h : w940399 D D d α) : L.w954675 e.H.L (v104270 F S α) := fun x => w150225 hS (by
  have k : ∀ z, v083616 α * ad D.L ℂ z = ad D.L ℂ (v083616 α *ᵥ z) * v083616 α := B.w883293 (Rat.castHom ℂ) h.2.1.1
  have r := f.fr.1.2.1
  rw [← e.hH.2.1] at r
  rw [← one_mulVec x, ← v208596 hS, ← mulVec_mulVec, mulVec_mulVec _ (v104270 F S α), Matrix.mul_assoc, ← r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (v104270 F S α),
    w937087 hS h, Matrix.mul_assoc, k, ← Matrix.mul_assoc, r, mulVec_mulVec _ (w364621 e F), Matrix.mul_assoc])
theorem w116630 (h : w940399 D D d α) (i j) : v104270 F S α i j ∈ w042989 e := by
  have a : (w364621 e F).map e.v.σ.toRingHom = w364621 e F := by
    conv_rhs => rw [← f.fr.2.1]
    exact Matrix.ext fun i j => (e.hK.1 (F i j).1).symm
  have b : (v083616 α).map e.v.σ.toRingHom = v083616 α := Matrix.ext fun _ _ => map_ratCast e.v.σ.toRingHom _
  refine ⟨show _ ∈ e.K from ?_, congrFun₂ (w150225 (g := (v104270 F S α).map e.v.σ.toRingHom) (g' := v104270 F S α) hS ?_) i j⟩
  · simp only [v104270, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (F i l).1.2 (SubfieldClass.ratCast_mem _ (α l k))) (S k j).1.2
  conv_lhs => rw [← a, ← Matrix.map_mul, w937087 hS h, Matrix.map_mul, a, b, ← w937087 hS h]
theorem v231836 : ∃ u, (w150603 e.H u).map e.w836620 = w150603 e.H u ∧ (p : ℂ) • (w364621 e F * v083616 e.δ) = w364621 e (w150603 e.H u * w237790 p e.H e.μ e.W) * w364621 e F := by
  obtain ⟨-, ν, t, ⟨ht, st⟩, l, v⟩ := f.ty1 1 1 ⟨0, ⟨⟨0, w150567⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩, fun x i l n u v => by
    rw [L.w611040, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
    rw [w501138, one_mulVec] at v
    rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, w089934 (pow_pos v387606.pos _), zero_mem _,
    fun x _ => by rw [L.w611040, zero_mulVec]⟩
  obtain ⟨τ, t', ⟨ht', -⟩, ⟨-, -, k, -⟩, v'⟩ := f.ty2 1 (-ν) fun i => by rw [dotProduct_neg, abs_neg]; exact l i
  obtain ⟨u, -, rfl⟩ := w476069.v011509.w468405.1 ht
  obtain ⟨u', -, rfl⟩ := w476069.v011509.w468405.1 ht'
  rw [pow_one] at k
  rw [one_mul, w014189] at v
  rw [w728465, ← Matrix.mul_assoc, ← w937087 hS k, Matrix.mul_assoc, ← Matrix.mul_smul, v, ← Matrix.mul_assoc, w014189 _ F] at v'
  have e1 := w150225 hS v'
  have e2 := congrArg (v104270 F S τ⁻¹ * ·) e1.symm
  simp only [← mul_assoc, mul_eq_one_comm.1 (w431910 hS k), one_mul] at e2
  have : w225860 p e.H e.μ 1 ν e.W = (p : e.W) ^ 1 • w237790 p e.H e.μ e.W := by
    rw [w237790, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => (congrArg _ ?_).trans (pow_add _ _ _))
    have a := w389279 (w119543 k) e1 i
    have b := w389279 (w119543 (w991288 k)) e2 i
    have := abs_le.1 (l i)
    have := abs_le.1 (w725154 e.tow681938 i)
    simp only [dotProduct_add, dotProduct_neg, Nat.cast_one, one_smul] at a b ⊢
    omega
  rw [this, mul_smul_comm, w714016, Matrix.smul_mul, two_mul, pow_add, mul_smul, pow_one, pow_one] at v
  exact ⟨u, st, smul_right_injective _ (Nat.cast_ne_zero.2 v387606.ne_zero) v⟩
theorem w578412 {d'} (h : w940399 D D d α) (h' : w940399 D D d' α') (o : w846758 e.w D α) (o' : w846758 e.w D α')
    (r : w287700 e.w.V (w364621 e F * v083616 α) (w364621 e F * v083616 α')) : w231743 e.w.V (v083616 (α' * α⁻¹)) := by
  obtain ⟨k, -, u, -, -, r⟩ := r.mul (v083616 α⁻¹)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w728465, w233892 h, Matrix.mul_one] at r
  rw [← mul_one (v083616 _), ← add_sub_cancel (w364621 e (S * F)) 1, mul_add, hS.2 _ _ (w138600 h' (w991288 h))]
  refine .add ?_ fun a b => (w623946 (w991288 h) o' (w950355 h o) (fun i => (1 - w364621 e (S * F)) i b) ((f.fr.1.2.2.1 _).1
    (funext fun i => ?_))).1 (fun i => w008213.v121055 (w528617 _) i b) a
  · rw [w014189, Matrix.mul_assoc, r]; exact (w528617 S).mul (u.mul (w528617 F))
  · change (w364621 e F * (1 - w364621 e (S * F) : w427199 D.n ℂ) : w387038 e) i b = 0
    rw [Matrix.mul_sub, w014189, ← Matrix.mul_assoc, v208596 hS, Matrix.one_mul, Matrix.mul_one, sub_self]; rfl
theorem inj {d'} (h3 : 3 < p) (h : w940399 D D d α) (h' : w940399 D D d' α') (o : w846758 e.w D α) (o' : w846758 e.w D α') (k : w342685 p α ∈ w784683 D p 3)
    (k' : w342685 p α' ∈ w784683 D p 3) (r : w287700 e.w.V (w364621 e F * v083616 α) (w364621 e F * v083616 α')) : ∃ γ ∈ D.w499190 3, α' = w430843 γ * α := by
  have q : w342685 p (α' * α⁻¹) ∈ w784683 D p 3 := by rw [w439922, ← w803080 h]; exact w459576 k' (w520097 h3 k)
  obtain ⟨γ, m, z⟩ := w728312 (w356084 e.w (j := 0) (w138600 h' (w991288 h)) q (by simpa using w578412 hS f h h' o o' r) (by
    rw [inv_eq_right_inv (w476069.v011509.w962140 (w518282 h') (w840396 h))]
    simpa using w578412 hS f h' h o' o r.symm)) (by simp) three_pos (w915672 h3) q
  exact ⟨γ, m, by rw [← z, mul_assoc, w840396 h, mul_one]⟩
theorem v807956 (w : w590302 p e.W) (K : ∀ A A' : w427199 e.s.N (w042989 e), L.w954675 e.H.L A → A * A' = 1 →
      w231743 (e.w.V.comap (w042989 e).subtype) (A * w071842 _ e.H e.μ 1 * A') → w231743 (e.w.V.comap (w042989 e).subtype) (A * w071842 _ e.H (-e.μ) 1 * A') →
      ∃ m m', L.w954675 e.H.L m' ∧ m' * m = 1 ∧ m' ∈ w476069.w681938 e.H _ (w476069.w095070 ⊤ e.μ) ∧ w231743 (e.w.V.comap (w042989 e).subtype) (A * m) ∧
        w231743 (e.w.V.comap (w042989 e).subtype) (m' * A')) (h : w940399 D D d α) (h1 : w940399 D D (p ^ N) (α * (e.δ ^ N)⁻¹)) (w271445 : 0 < j)
    (h2 : w940399 D D (p ^ j) (α * e.δ ^ j * α⁻¹)) : ∃ Γ, w938593 p e.H (w476069.w095070 ⊤ e.μ) N Γ ∧ Γ.map e.w836620 = Γ ∧
      w287700 e.w.V (w364621 e (Γ * w237790 p e.H e.μ e.W ^ N) * w364621 e F) ((p : ℂ) ^ (2 * N) • (w364621 e F * v083616 α)) := by
  obtain ⟨u, w592866, dl⟩ := v231836 hS f
  have w857491 : ∀ j, (p : ℂ) ^ j • (w364621 e F * v083616 (e.δ ^ j)) = w364621 e (w150603 e.H u * w237790 p e.H e.μ e.W) ^ j * w364621 e F := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, pow_succ e.δ, w728465, ← Matrix.mul_assoc, ← Matrix.smul_mul, ih, Matrix.mul_assoc,
        ← Matrix.mul_smul, dl, pow_succ, Matrix.mul_assoc]
  have w749756 := (w285142 f.del.1 f.del.2 N).1
  have w351761 : w364621 e (w150603 e.H u⁻¹ * w237790 p e.H (-e.μ) e.W) ^ j * w364621 e (w150603 e.H u * w237790 p e.H e.μ e.W) ^ j = (p : ℂ) ^ (j + j) • 1 := by
    rw [← w803715, ← w803715, ← w014189, ← w243675, ← w714016, smul_one_eq_diagonal]
    simp only [w150603, w237790, diagonal_mul_diagonal, diagonal_pow]
    refine congrArg (w364621 e ∘ diagonal) (funext fun i => ?_)
    have := abs_le.1 (w725154 e.tow681938 i)
    rw [Pi.pow_apply, Pi.pow_apply, ← mul_pow, mul_mul_mul_comm, ← Units.val_mul, ← w476069.v011509.w256484, inv_mul_cancel, ← pow_add, dotProduct_neg,
      show (1 - -(e.H.wt i ⬝ᵥ e.μ)).toNat + (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 2 by omega, ← two_mul, pow_mul]
    simp [v157470]
  obtain ⟨β, rfl⟩ : ∃ β, α = β * e.δ ^ N := ⟨_, by rw [mul_assoc α, w840396 w749756, mul_one]⟩
  rw [mul_assoc, w518282 w749756, mul_one] at h1
  have r := w431910 hS h1
  have l := mul_eq_one_comm.1 r
  have w223984 : v104270 F S β * w364621 e (w150603 e.H u * w237790 p e.H e.μ e.W) ^ j * v104270 F S β⁻¹ = (p : ℂ) ^ j • v104270 F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹) := by
    rw [v104270.eq_1 F S β⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (w364621 e F), ← w857491, Matrix.mul_smul, ← Matrix.mul_assoc,
      w937087 hS h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_inv_rev, mul_assoc β, pow_mul_comm, ← mul_assoc, mul_assoc β, mul_assoc (e.δ ^ j),
      w518282 w749756, mul_one, v104270, w728465, w728465, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have y2 : v104270 F S β * w364621 e (w150603 e.H u⁻¹ * w237790 p e.H (-e.μ) e.W) ^ j * v104270 F S β⁻¹ = (p : ℂ) ^ j • v104270 F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹)⁻¹ :=
    smul_right_injective _ (v918797 (p := p) j) (by
      dsimp only
      rw [← mul_one (_ * _ * _), ← w431910 hS h2, ← mul_smul_comm, ← smul_mul_assoc, ← w223984, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (v104270 F S β),
        l, mul_one, mul_assoc (v104270 F S β), w351761, mul_smul_comm, mul_one, smul_mul_assoc, r, smul_mul_assoc, one_mul, pow_add, mul_smul])
  have w674330 := w561172 w w271445 l (w725154 e.tow681938) u (w223984 ▸ Nat.cast_pow (α := ℂ) p j ▸ w119543 h2)
  have w399631 := w561172 w w271445 l (fun i => by rw [dotProduct_neg, abs_neg]; exact w725154 e.tow681938 i) u⁻¹ (y2 ▸ Nat.cast_pow (α := ℂ) p j ▸ w119543 (w991288 h2))
  have a1 := Nat.cast_pow (α := ℂ) p N ▸ w119543 (F := F) (S := S) h1
  have a2 := Nat.cast_pow (α := ℂ) p N ▸ w119543 (F := F) (S := S) (w991288 h1)
  have hm := w652643 hS f h1
  rw [w728465, ← Matrix.mul_assoc, ← w937087 hS h1, Matrix.mul_assoc, two_mul, pow_add, mul_smul, ← Matrix.mul_smul, w857491]
  let s := (w042989 e).subtype.mapMatrix (m := Fin e.s.N)
  obtain ⟨A, a⟩ : ∃ A, s A = v104270 F S β := ⟨of fun i j => ⟨_, w116630 hS f h1 i j⟩, rfl⟩
  obtain ⟨A', a'⟩ : ∃ A, s A = v104270 F S β⁻¹ := ⟨of fun i j => ⟨_, w116630 hS f (w991288 h1) i j⟩, rfl⟩
  have pm : ∀ ν, w071842 ℂ e.H ν 1 = s (w071842 _ e.H ν 1) := fun ν => ((diagonal_map (map_zero _)).trans (by simp [w071842, apply_ite])).symm
  rw [← a] at r l w674330 w399631 a1 hm ⊢
  rw [← a'] at r l w674330 w399631 a2
  rw [pm, ← map_mul, ← map_mul] at w674330 w399631
  obtain ⟨m, m', w747348, w583709, w462446, w810668, w623347⟩ := K A A' (w693822 (w042989 e).subtype.injective hm)
    (Matrix.map_injective (w042989 e).subtype.injective (show s _ = s _ by rw [map_mul, r, map_one])) w674330 w399631
  replace w583709 : s m' * s m = 1 := by rw [← map_mul, w583709, map_one]
  replace w810668 : w231743 e.w.V (s A * s m) := map_mul s A m ▸ w810668
  replace w623347 : w231743 e.w.V (s m' * s A') := map_mul s m' A' ▸ w623347
  have fx : ∀ m i j, ((p : ℂ) ^ N • s m) i j ∈ w042989 e := fun m i j => mul_mem (pow_mem (natCast_mem _ p) N) (m i j).2
  obtain ⟨Γ, c1, c2⟩ := toW (fx m') (by have := w623347.mul a1; rwa [mul_smul_comm, mul_assoc, l, mul_one] at this)
  obtain ⟨Γ', w915672, -⟩ := toW (fx m) (by have := a2.mul w810668; rwa [smul_mul_assoc, ← mul_assoc, l, one_mul] at this)
  have w504903 : w150603 e.H u ^ N = w150603 e.H (u ^ N) := N.rec (by simp [w476069.v011509.w241829]) fun N ih => by rw [pow_succ, pow_succ, ih, w476069.v011509.w119666]
  refine ⟨Γ * w150603 e.H (u ^ N), w920545 (Γ' := w150603 e.H (u ^ N)⁻¹ * Γ') ((w476069.w791900 _ w747348).mul (w476069.w791900 (w507647 e) (w476069.v011509.w713257 (u ^ N))))
    (w476069.v011509.w962140 w583709 ((w014189 _ _).symm.trans (by rw [w476069.v011509.w798973, w243675]))) (w476069.w680974 (fun i j c => ?_) (fun i j c => ?_) (w476069.v011509.v674825 _))
    (by rw [w014189, c1, smul_mul_assoc]; rfl) (by rw [w014189, w915672, mul_smul_comm]), ?_, _, _, w810668, w623347, ?_, ?_⟩
  · exact (congrArg (w042989 e).subtype (w462446 i j c)).trans (map_zero _)
  · exact (congrArg (w507647 e) (w476069.w310763 (zero_mem _) _ i j c)).trans (map_zero _)
  · rw [Matrix.map_mul, c2, ← w504903, Matrix.map_pow, w592866]
  · exact w476069.v011509.w962140 w583709 l
  · rw [← w504903, mul_assoc Γ, ← Commute.mul_pow (commute_diagonal _ _), w014189 Γ, c1, w803715, smul_mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc (s m'), ← Matrix.mul_assoc (_ * s m), mul_assoc, mul_eq_one_comm.1 w583709, mul_one]

end w581521.w556393.w662836
