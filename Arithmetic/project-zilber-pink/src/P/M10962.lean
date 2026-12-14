import P.M12003
import P.M49144
import P.M18852

set_option autoImplicit false
noncomputable section
namespace w581521.w925767
open MvPolynomial Set
open w810138.F hiding v556251 w989219 dim w316019 w061664 v043199
open w810138 (w478944)
open v805736.w446365 (w844588 v748001)
variable {A κ : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} {w060384 w203621 : Set A → Prop} {V S : Set A}

abbrev w892880 (w060384 : Set A → Prop) (V : Set A) : Set A → Prop := Maximal fun S => w060384 S ∧ S ⊆ V
theorem w173848 (h : 𝓕 ⊆ 𝓕') (c : w810138.F.v556251 X 𝓕 V) : w810138.F.v556251 X 𝓕' V := c.imp fun _ a => ⟨a.1.trans h, a.2⟩
theorem w336052 (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : w704162 θ K ⊆ w704162 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
section
variable (n1 : w966260) (n : w937705 X 𝓕)
include n1 n
theorem w494901 {W W'} (a : w810138.F.w989219 X 𝓕 W) (b : w810138.F.w989219 X 𝓕 W') (l : W ⊆ W') (d : w810138.F.dim X 𝓕 W' ≤ w810138.F.dim X 𝓕 W) : W = W' :=
  by_contra fun e => (((n1 _ _ _ n).2.2.2.2 W a).2 W' b (l.ssubset_of_ne e)).not_ge d
theorem w196497 (s : w755641 X 𝓕 w060384) (h : w892880 w060384 V S) : w810138.F.w061664 X 𝓕 w060384 V S := ⟨s.1 S h.1.1, h.1.2, fun W w l u => by
  have a : sInf {m | ∃ T, w060384 T ∧ S ⊆ T ∧ w810138.F.dim X 𝓕 T = m} ≤ w810138.F.dim X 𝓕 S := Nat.sInf_le ⟨S, h.1.1, subset_rfl, rfl⟩
  obtain ⟨T₀, t₀, -⟩ := s.2 W w
  obtain ⟨T, t1, t2, w823203⟩ := Nat.sInf_mem (s := {m | ∃ T, w060384 T ∧ W ⊆ T ∧ w810138.F.dim X 𝓕 T = m}) ⟨_, T₀, t₀.1, t₀.2, rfl⟩
  have : w810138.F.dim X 𝓕 W < w810138.F.dim X 𝓕 T := not_le.1 fun d => l.2 (h.2 ⟨w494901 n1 n w (s.1 T t1) t2 d ▸ t1, u⟩ l.1)
  unfold w810138.F.w316019
  omega⟩
theorem w520101 (s : ∀ S, w060384 S → w810138.F.w989219 X 𝓕 S) (h : w060384 S) (l : S ⊆ V) : ∃ Q, w892880 w060384 V Q ∧ S ⊆ Q := by
  have w236842 : BddAbove (w810138.F.dim X 𝓕 '' {T | (w060384 T ∧ T ⊆ V) ∧ S ⊆ T}) :=
    ⟨w810138.F.dim X 𝓕 X, forall_mem_image.2 fun T t => (n1 _ _ _ n).2.2.2.1 _ _ (w844588.1 (s T t.1.1).1).1⟩
  obtain ⟨Q, ⟨a, b⟩, e⟩ := Nat.sSup_mem ⟨_, mem_image_of_mem _ (show S ∈ {T | (w060384 T ∧ T ⊆ V) ∧ S ⊆ T} from ⟨⟨h, l⟩, subset_rfl⟩)⟩ w236842
  exact ⟨Q, ⟨a, fun T t u => (w494901 n1 n (s Q a.1) (s T t.1) u ((le_csSup w236842 ⟨T, ⟨t, b.trans u⟩, rfl⟩).trans e.ge)).ge⟩, b⟩
theorem w667797 (s : ∀ S, w060384 S → w810138.F.w989219 X 𝓕 S) {𝒞 : Set (Set A)} (f : 𝒞.Finite) (c : ∀ Y ∈ 𝒞, w810138.F.v556251 X 𝓕 Y ∧ Y ⊆ V)
    (h : ∀ Y ∈ 𝒞, {S | w892880 w060384 Y S}.Finite) (u : ∀ S, w060384 S → S ⊆ V → S ⊆ ⋃₀ 𝒞) : {S | w892880 w060384 V S}.Finite :=
  (f.biUnion h).subset fun S a =>
    let ⟨Y, y, l⟩ := ((n1 _ _ _ n).2.2.1 𝒞 f fun Y y => (c Y y).1).2 S (s S a.1.1) (u S a.1.1 a.1.2)
    mem_biUnion y ⟨⟨a.1.1, l⟩, fun _ t => a.2 ⟨t.1, t.2.trans (c Y y).2⟩⟩
theorem w407106 (s : ∀ S, w060384 S → w810138.F.w989219 X 𝓕 S) (v : w810138.F.v556251 X 𝓕 V)
    (h : ∀ Y, w810138.F.w989219 X 𝓕 Y → Y ⊆ V → {S | w892880 w060384 Y S}.Finite) : {S | w892880 w060384 V S}.Finite :=
  w667797 n1 n s ((n1 _ _ _ n).2.1 V v).1 (fun _ y => ⟨y.1.1.1, y.1.2⟩) (fun Y y => h Y y.1.1 y.1.2)
    fun _ _ l => l.trans ((n1 _ _ _ n).2.1 V v).2.le
variable {G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} (c : v748001 a Λ X 𝓕 𝓕') (s : ∀ S, w060384 S → w810138.F.w989219 X 𝓕 S)
  (s2 : ∀ S', w203621 S' ↔ ∃ S, w060384 S ∧ S' = v609327 a ⊤ S)
include c s s2
theorem w231199 (n' : w937705 X 𝓕') (s1 : ∀ S, w060384 S → ∀ γ, w060384 (a γ '' S))
    (h : ∀ V, w810138.F.w989219 X 𝓕' V → {S | w892880 w203621 V S}.Finite) (V₀) (v₀ : w810138.F.w989219 X 𝓕 V₀) : {S | w892880 w060384 V₀ S}.Finite := by
  by_contra w757149
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | w810138.F.w989219 X 𝓕 V ∧ ¬ {S | w892880 w060384 V S}.Finite} ⟨V₀, v₀, w757149⟩ fun _ u => u.1.1
  choose! f f1 f2 using fun S' => (s2 S').1
  have i := (n1 _ _ _ n).1
  have w833695 := fun {W} (w : w810138.F.w989219 X 𝓕 W) => v805736.w446365.w997941 c.act (w844588.1 w.1).1
  refine hV (w667797 n1 n s (((h _ (c.v121055 v)).biUnion fun S' u => (c.w590779 _ (s _ (f1 S' u.1.1)).1).1).image (V ∩ ·)) ?_ ?_ ?_)
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    exact ⟨i _ _ v.1 (s _ (s1 _ (f1 S' u.1.1) γ)).1, inter_subset_left⟩
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    have w := s1 _ (f1 S' u.1.1) γ
    refine w407106 n1 n s (i _ _ v.1 (s _ w).1) fun Y y l => by_contra fun z => hV ?_
    have l' := (m ⟨y, z⟩ (l.trans inter_subset_left)).trans (l.trans inter_subset_right)
    have := c.strict n.wf v.1 (s _ w) l' (fun _ ⟨x, x1, w838305⟩ => u.1.2 ((f2 S' u.1.1).ge ⟨γ, trivial, x, x1, w838305.symm⟩))
    exact (finite_singleton _).subset fun S b => (b.1.2.trans l').antisymm (b.2 ⟨w, this⟩ (b.1.2.trans l'))
  · intro S b l x u
    obtain ⟨Q, q, l'⟩ := w520101 n1 n' (w060384 := w203621) (fun S' t => (f2 S' t).symm ▸ c.v121055 (s _ (f1 S' t))) ((s2 _).2 ⟨S, b, rfl⟩)
      (v805736.w446365.w081381 l)
    obtain ⟨γ, -, y, w223984, y2⟩ := (f2 Q q.1.1).le (l' (w833695 (s S b) u))
    exact ⟨_, ⟨_, mem_biUnion q ⟨γ, trivial, rfl⟩, rfl⟩, l u, y, w223984, y2.symm⟩
theorem w947446 (h : ∀ V, w810138.F.w989219 X 𝓕 V → {S | w892880 w060384 V S}.Finite) (v : w810138.F.v556251 X 𝓕' V) : {S | w892880 w203621 V S}.Finite :=
  ((w407106 n1 n s ((c.cl V).1 v).1 fun Y y _ => h Y y).image (v609327 a ⊤)).subset fun S' b => by
    obtain ⟨S, u, rfl⟩ := (s2 S').1 b.1.1
    obtain ⟨Q, q, l⟩ := w520101 n1 n s u ((v805736.w446365.w997941 c.act (w844588.1 (s S u).1).1).trans b.1.2)
    exact ⟨Q, q, (b.2 ⟨(s2 _).2 ⟨Q, q.1.1, rfl⟩, (v805736.w446365.w081381 q.1.2).trans ((c.cl V).1 v).2.le⟩ (v805736.w446365.w081381 l)).antisymm
      (v805736.w446365.w081381 l)⟩
end

theorem w375114 (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ, (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ ((k + 1 + 1 : ℕ) : ℝ)⁻¹ → d ≤ D := by
  refine ⟨⌈C⌉₊ ^ (k + 1 + 1) * (c + 1), fun d h => ?_⟩
  obtain rfl | d0 := d.eq_zero_or_pos
  · exact Nat.zero_le _
  have := pow_le_pow_left₀ d.cast_nonneg (h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))) (k + 1 + 1)
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at this
  have t : d ^ (k + 1 + 1) ≤ ⌈C⌉₊ ^ (k + 1 + 1) * (c * d ^ k + 1) := by exact_mod_cast this
  have p := pow_pos d0 k
  refine le_of_mul_le_mul_right (((pow_succ' d k).ge.trans (Nat.pow_le_pow_right d0 (Nat.le_succ _))).trans (t.trans ?_)) p
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)
variable {θ : A → κ → ℂ} {p q : A} {σ : ℂ ≃+* ℂ}
theorem w203803 {x y : κ → ℂ} (h : w478944 x y) : w478944 y x :=
  let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem w864450 {x y z : κ → ℂ} (h : w478944 x y) (h' : w478944 y z) : w478944 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem w460264 {E d} {x y : κ → ℂ} (h : w047238 E d x) (e : w478944 x y) : w047238 E d y := by
  obtain ⟨s, a, rfl⟩ := e
  exact h.imp fun L b => ⟨b.1, b.2.1, fun i j => (congrArg (· ∈ L) (mul_div_mul_left (x j) (x i) a)).mpr (b.2.2 i j)⟩
theorem w909157 {c₀} (h : θ p c₀ ≠ 0) : w478944 (θ p) (v343061 θ c₀ p) := ⟨_, inv_ne_zero h, funext fun _ => div_eq_inv_mul _ _⟩
theorem w118142 {x y : κ → ℂ} (e : w478944 x y) {P : MvPolynomial κ ℂ} {k} (h : P.IsHomogeneous k) : eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, a, rfl⟩ := e
  rw [w406886.w145791 h, mul_eq_zero, or_iff_right (pow_ne_zero _ a)]
theorem w698871 (h : v089376 X θ σ p q) : v089376 X θ σ.symm q p := by
  obtain ⟨a, b, s, c, e⟩ := h
  exact ⟨b, a, w203803 ⟨σ.symm s, (map_ne_zero _).2 c, funext fun i => by simp [e]⟩⟩
theorem w607515 (h : v089376 X θ σ p q) {P : MvPolynomial κ ℂ} {k} (a : P.IsHomogeneous k) :
    eval (θ q) (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  rw [w118142 h.2.2 (a.map _), ← σ.map_eq_zero_iff (x := eval (θ p) P)]
  exact Eq.congr_left (map_eval σ.toRingHom (θ p) P).symm
theorem w674708 (h : v089376 X θ σ p q) {x y} (h' : v089376 X θ σ x y) (m : x ∈ v807956 X θ w340002 p) : y ∈ v807956 X θ w340002 q := ⟨h'.2.1, by
  rintro _ ⟨k, P, a, b, rfl⟩ z
  exact (w607515 (w698871 h') a).1 (m.2 _ ⟨k, _, a.map _, fun μ => by
    rw [coeff_map]
    exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (b μ)).algHom σ.symm.toRingHom.toRatAlgHom), rfl⟩
    ((w607515 (w698871 h) a).2 z))⟩
theorem v288850 {E : Subfield ℂ} (h : w810138.F.v556251 X (w704162 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) {t : Fin w → ℂ}
    (ht : ∀ i, t i ∈ E) : w810138.F.v556251 X (w704162 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  refine w844588.2 ⟨fun _ a => (w844588.1 h).1 a.1, fun x a b => ?_⟩
  by_cases v : x ∈ V
  · obtain ⟨i, e⟩ := not_forall.1 fun e => b ⟨v, e⟩
    refine ⟨_, ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
      fun m => ?_, rfl⟩, by simpa [sub_eq_zero] using e, fun y u => by simp [u.2 i]⟩
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
    refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
    all_goals first | exact E.one_mem | exact E.zero_mem
  · exact ((w844588.1 h).2 x a v).imp fun f u => ⟨u.1, u.2.1, fun y z => u.2.2 y z.1⟩
end w581521.w925767
