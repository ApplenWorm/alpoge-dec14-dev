import P.M44201

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w179553
open MvPolynomial hiding funext
open w810138.F w340244 w534253
open v511044 (v121055 w787654 ev w450358)

variable {G A ι : Type} [Group G] [MulAction G A] [Fintype ι] {T : w534253 G A} {z : A → ι → ℂ} {a b N r k w n e c : ℕ} {g : G}
  {W W' B Y : Set A}
theorem w839461 {τ : Type} {s s' : A → τ → ℂ} (h : w151012 W s) (l : ∀ y ∈ W, ∃ y' ∈ W', ∃ c : ℂ, s y = c • s' y') : w151012 W' s' :=
  fun j P p q => h j P p fun y m => by
    obtain ⟨y', m', c, e⟩ := l y m
    rw [e]; exact (w771673.v081207 p c _).trans (mul_eq_zero_of_right _ (q y' m'))
def w879198 (z : A → ι → ℂ) (W : Set A) (n : ℕ) : Prop := ∃ I : Fin n → ι, w151012 W fun y => z y ∘ I
theorem w879198.mono (h : w879198 z W n) (l : W ⊆ W') : w879198 z W' n := h.imp fun _ p => w839461 p fun y m => ⟨y, l m, 1, (one_smul _ _).symm⟩
theorem v481252 (l : g ∈ T.w433119 r) (e : a + 2 * r ≤ b) (h : ∀ x ∈ B, g • x ∈ w557745 (T.Γ a) Y) : ∀ x ∈ w557745 (T.Γ b) B, g • x ∈ w557745 (T.Γ a) Y := by
  rintro _ ⟨γ, p, x, m, rfl⟩
  simpa [mul_smul] using w207126 (T.w391106 r a b e g l γ p) (h x m)
theorem w298207 (s : T.w056596 a W) (l : B ⊆ W) (w236842 : ∀ α : G, (∀ x ∈ B, α • x ∈ W) → α ∈ T.w433119 r) : ∃ H : Subgroup G,
    (∀ α : G, (∀ x ∈ B, α • x ∈ w557745 (T.Γ (a + 2 * r)) B) → α ∈ H) ∧ ∀ h ∈ H, ∀ x ∈ B, h • x ∈ W := by
  have c1 : ∀ h ∈ Submonoid.closure {α : G | ∀ x ∈ B, α • x ∈ w557745 (T.Γ (a + 2 * r)) B}, ∀ α : G, (∀ x ∈ B, α • x ∈ W) →
      ∀ x ∈ B, (α * h) • x ∈ W := fun h m => by
    induction m using Submonoid.closure_induction with
    | mem h m => exact fun α p x q => mul_smul α h x ▸ w410016 s (v481252 (w236842 α p) le_rfl (fun x q => w885309 (p x q)) _ (m x q))
    | one => simp only [mul_one]; exact fun _ p => p
    | mul u v _ _ p q => exact fun α t => mul_assoc α u v ▸ q _ (p α t)
  have c2 := fun (h : G) m => one_mul h ▸ c1 h m 1 fun x q => (one_smul G x).symm ▸ l q
  refine ⟨⟨Submonoid.closure _, fun {δ} m => ?_⟩, fun α p => Submonoid.subset_closure p, c2⟩
  obtain ⟨S, hS⟩ := T.fin r (a + 2 * r)
  choose t t1 t2 using fun n : ℕ => hS _ (w236842 _ (c2 _ (pow_mem m n)))
  obtain ⟨i, j, lt, q⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem t1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem (t2 i) (inv_mem (t2 (i + j + 1)))
  rw [show δ⁻¹ = δ ^ j * (δ ^ i * (t i)⁻¹ * (δ ^ (i + j + 1) * (t (i + j + 1))⁻¹)⁻¹) by rw [← q]; group]
  exact mul_mem (pow_mem m j) (Submonoid.subset_closure fun x p => ⟨_, this, x, p, rfl⟩)
theorem v645221 {H : Subgroup G} (w579066 : 0 < w) (w085426 : a ≤ b) (bN : b ≤ N) (s : T.w734571 N B) (l : T.Γ b ≤ H)
    (h : ∀ δ ∈ T.Γ a, (∀ x ∈ B, δ • x ∈ w557745 (T.Γ b) B) → δ ∈ H) : ∃ C, ∀ K m, v594145 (T.F a (K + w * C)) B m →
      v594145 (T.F b K) (w557745 (T.Γ a ⊓ H) B) ((T.Γ b).relIndex (T.Γ a ⊓ H) * m) := by
  classical
  obtain ⟨σ, r1, r2, w080042⟩ := v302180 (T.w344810 (T.w997767 a) b)
  have w246440 := (w383938 bN s.1).1
  obtain ⟨y, w223984, y2⟩ := Set.not_subset.1 fun u => by
    obtain ⟨_, ⟨p, rfl⟩, v⟩ := (T.v482476 (Set.finite_range fun p : {q // σ q ∈ H} × {q // σ q ∉ H} =>
      {x | ((σ p.2)⁻¹ * σ p.1) • x ∈ w557745 (T.Γ b) B}) (by
        rintro _ ⟨p, rfl⟩; exact w991796 (T.w997767 a _ (mul_mem (inv_mem (r1 _)) (r1 _))) bN w246440)).2 B s u
    exact p.2.2 (by simpa using mul_mem p.1.2 (inv_mem (h _ (mul_mem (inv_mem (r1 _)) (r1 _)) v)))
  obtain ⟨C, χ, x⟩ := v231836 (T.v482476 (Set.finite_range fun q : {q // σ q ∉ H} => {x | (σ q)⁻¹ • x ∈ w557745 (T.Γ b) B}) (by
      rintro _ ⟨p, rfl⟩; exact w991796 (T.w997767 a _ (inv_mem (r1 _))) le_rfl w246440)).1 (fun q : {q // σ q ∈ H} => σ q • y)
    (fun q => ⟨T.mem _ _ (w654173 s.1 w223984), by rintro ⟨_, ⟨p, rfl⟩, u⟩; exact y2 ⟨_, ⟨(q, p), rfl⟩, by simpa [mul_smul] using u⟩⟩)
    (w585623 (β := 1) (by simpa using fun q _ => T.anti a.zero_le (r1 q)) (by simpa using fun _ z => T.anti b.zero_le z)
      (fun q q' u => Subtype.ext (w080042 _ _ u)) (w654173 s.1 w223984)) w w579066
  refine ⟨C, fun K m u => w879698 (m := Fintype.card {q // σ q ∈ H} * m) (fun f hf => ?_) (Nat.mul_le_mul_right _ (w466293
    (T.w344810 (H := T.Γ a ⊓ H) (fun g p => T.w997767 a g p.1) b) (fun q : {q // σ q ∈ H} => σ q) (fun q => ⟨r1 _, q.2⟩) fun q q' u => Subtype.ext (w080042 _ _ u))) subset_rfl⟩
  obtain ⟨c, c0, v⟩ := w771673.w444589 u _ (fun i t => trace r1 r2 w080042 ((T.w457948 b).w779923.mul _ _ _ (hf t) _ (x i).1)) (by simp)
  have w085608 := v248192 (T.w457948 b).w779923 hf c
  have := v409239 (T.w457948 N).w779923 (w753831 (T.w457948 N) s) (fun i j : {q // σ q ∈ H} => w090596 (T.w997767 a _ (r1 j)) bN (x i).1)
    (fun j => w090596 (T.w997767 a _ (r1 j)) bN w085608) w223984 (fun i j => (w542096 (w654173 s.1 w223984)).trans ((x i).2.2 j)) fun y m i => by
      rw [← v i y m]
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← Fintype.sum_subtype_add_sum_subtype fun q => σ q ∈ H, Finset.sum_eq_zero (s := (Finset.univ : Finset {q // σ q ∉ H}))
        fun q _ => by simp [v276258, (x i).2.1 (σ q • y) ⟨_, ⟨q, rfl⟩, w885309 (by simpa using m)⟩], add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [v276258, Pi.mul_apply, pow_add, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
  refine ⟨c, c0, ?_⟩
  rintro _ ⟨g, p, y, m, rfl⟩
  obtain ⟨q, t⟩ := r2 g p.1
  simpa [mul_smul] using (w085608.2 _ t _ (T.mem (σ q) y (w654173 s.1 m))).trans (mul_eq_zero_of_right _
    ((w542096 (w654173 s.1 m)).1 (this ⟨q, by simpa using H.mul_mem (inv_mem (l t)) p.2⟩ y m)))

structure w996839 (T : w534253 G A) (z : A → ι → ℂ) (w : ℕ) : Prop where
  w579066 : 0 < w
  w357546 : ∀ i, (z · i) ∈ T.F 0 w
  ne : ∀ y ∈ T.Ω, ∃ i, z y i ≠ 0
  int : ∀ a k, ∀ f ∈ T.F a (w * k), w279144 T.Ω k f z
  w432168 : w249791
  w456038 : v575289
  w475049 : v952115
variable (Z : w996839 T z w)
include Z
theorem w863586 (s : T.w734571 a W) : n ≤ T.w293545 a W ↔ w879198 z W (n + 1) := by
  have M := T.w457948 a
  refine (w463547 Z.w456038 Z.w475049 T.w595371 M.w457948.1 s n).trans ⟨fun ⟨I, p⟩ => Z.w432168 _ _ _ _ _ _ _ _ _ M.w779923 (w753831 M s) M.w457948.2.1 Z.w579066 (fun _ => M.w457948.2.2 _)
    (fun i => w146300 a.zero_le (Z.w357546 i)) p fun f q => (Z.int _ _ f q).imp fun P u => ⟨u.1, u.2.1, fun y m => u.2.2 y (w654173 s.1 m)⟩,
    fun ⟨I, p⟩ => Z.w432168 _ _ _ _ _ _ _ _ _ M.w779923 (w753831 M s) Z.w579066 M.w457948.2.1 (fun _ => w146300 a.zero_le (Z.w357546 _)) M.w457948.2.2 p fun f q => ?_⟩
  obtain ⟨P, u, v⟩ := M.full _ f q
  refine ⟨_, Polynomial.monic_X_sub_C P, fun m => ?_, fun y m => by simp [v y (w654173 s.1 m)]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  · simpa using u.neg
  · simpa using isHomogeneous_one _ _
  · simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _
theorem w128120 (l : B ⊆ T.Ω) (h : w879198 z (w557745 (T.Γ a) B) n) : w879198 z B n := h.imp fun I p => w839461 p (by
  rintro _ ⟨γ, q, x, m, rfl⟩
  exact ⟨x, m, _, funext fun i => (Z.w357546 _).2 γ (T.anti a.zero_le q) x (l m)⟩)
theorem w194604 (s : T.w734571 N B) (l : g ∈ T.w433119 r) (e : 2 * r ≤ N) (h : w879198 z B n) : w879198 (fun y i => T.v276258 g w (z · i) y) B n := by
  obtain ⟨I, p⟩ := h
  refine Z.w432168 _ _ _ _ _ _ _ _ _ (T.w457948 N).w779923 (w753831 (T.w457948 N) s) Z.w579066 Z.w579066 (fun _ => w146300 N.zero_le (Z.w357546 _))
    (fun i => w090596 l (by omega) (Z.w357546 i)) p fun f q => (Z.int _ _ _ (w090596 (T.inv _ _ l) le_rfl q)).imp fun P u =>
      ⟨u.1, u.2.1, fun y m => ?_⟩
  have o := w654173 s.1 m
  have w271445 := pow_ne_zero w (T.w692588 g g y o).1
  have w630743 : T.J 1 y = 1 := by simpa [(T.w692588 1 1 y o).1] using (T.w692588 1 1 y o).2
  have v := u.2.2 _ (T.mem g y o)
  rw [w183191 o, inv_mul_cancel, pow_mul, show z (g • y) = T.J g y ^ w • fun i => T.v276258 g w (z · i) y from
    funext fun i => (mul_div_cancel₀ _ w271445).symm, show T.v276258 1 (w * w) f y = f y by simp [v276258, w630743]] at v
  exact (mul_eq_zero.1 ((w771673.sc₂ u.2.1 _ _ _).symm.trans v)).resolve_left (pow_ne_zero _ w271445)
theorem v388482 {H : Subgroup G} {β : G} {r' : ℕ} (s : T.w734571 N B) (l : ∀ h ∈ H, h ∈ T.w433119 r ∧ β * h * β⁻¹ ∈ T.Γ 0 ∧ ∀ x ∈ B, h • x ∈ Y)
    (l' : β ∈ T.w433119 r') (e1 : 2 * r' ≤ b) (e2 : b + 2 * r ≤ N) (rk : w879198 z B (e + 1)) :
    ∃ C, ∀ k, w112245 (T.F b (w * k + w * C)) Y ((T.Γ b).relIndex H * (k + e).choose e) := by
  obtain ⟨ρ, r1, r2, w080042⟩ := v302180 (T.w344810 (fun h m => (l h m).1) b)
  obtain ⟨I, p⟩ := w194604 Z s l' (by omega) rk
  obtain ⟨y, w223984⟩ := s.2.1
  obtain ⟨C, χ, x⟩ := v231836 (T.w595371 _ _ _ _ _ (T.w457948 b).w457948.1).1.empty (fun q => ρ q • y) (fun q => ⟨T.mem _ _ (w654173 s.1 w223984), id⟩)
    (w585623 (fun q => (l _ (r1 q)).2.1) (T.w391106 r' 0 b (by omega) β l') w080042 (w654173 s.1 w223984)) w Z.w579066
  have w942729 := fun i => w090596 (b := b) l' (by omega) (Z.w357546 (I i))
  refine ⟨C, fun k => w787654 (T.w457948 b).w779923 w942729 (fun i => (x i).1) fun P h v => funext fun q => p k _ (h q) fun y m => (ev _ _ y).symm.trans
    (v409239 (T.w457948 N).w779923 (w753831 (T.w457948 N) s) (fun j i => w090596 (l _ (r1 j)).1 e2 (x i).1) (fun i => w146300 (by omega) (v511044.v509008 (T.w457948 b).w779923 w942729 (h i)))
      w223984 (fun j i => ((w542096 (w654173 s.1 w223984)).trans ((x i).2.2 j)).trans ne_comm) (fun y m j => ?_) q y m)⟩
  have o := w654173 s.1 m
  have w271445 := (T.w692588 β (ρ j) y o).1
  have u := v _ ((l _ (r1 j)).2.2 y m)
  rw [Finset.sum_apply] at u
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ (T.J (ρ j) y ^ (w * C) * (T.J (ρ j) y ^ w) ^ k)).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) u))).resolve_left (by simp [w271445])
  rw [Pi.mul_apply, ev, ev, show (fun i => T.v276258 β w (z · (I i)) (ρ j • y)) = T.J (ρ j) y ^ w • fun i => T.v276258 β w (z · (I i)) y from
    funext fun i => w476704 (Z.w357546 _) (l _ (r1 j)).2.1 o]
  refine Eq.trans ?_ (congrArg (· * _) (w771673.v081207 (h i) _ _)).symm
  rw [v276258, mul_mul_mul_comm, mul_div_cancel₀ _ (pow_ne_zero _ w271445), mul_comm]; rfl
def w488775 (T : w534253 G A) (a : ℕ) (W : Set A) : Prop := ∃ r, ∀ (α : G) N B, a ≤ N → T.w734571 N B → B ⊆ W → W ⊆ w557745 (T.Γ a) B →
  (∀ x ∈ B, α • x ∈ W) → α ∈ T.w433119 r
variable (fx : ∀ H : Subgroup G, (∃ r, ∀ h ∈ H, h ∈ T.w433119 r) → ∃ β, ∀ h ∈ H, β * h * β⁻¹ ∈ T.w433119 c) {S : Finset G}
  (hS : ∀ g ∈ T.w433119 c, ∃ t ∈ S, g * t⁻¹ ∈ T.Γ 0)
include fx hS
theorem v498322 (s : T.w734571 a W) (s0 : T.w734571 N B) (w466947 : a ≤ N) (l : B ⊆ W) (l' : W ⊆ w557745 (T.Γ a) B) (w236842 : w488775 T a W) {τ : Type} [Fintype τ]
    (α : τ → G) (hα : ∀ i, ∀ x ∈ B, α i • x ∈ W) (inj : ∀ i j, α i * (α j)⁻¹ ∈ T.Γ a → i = j) (rk : w879198 z W (e + 1)) :
    ∃ d C, Fintype.card τ ≤ 2 * S.card * d ∧ ∀ k, w112245 (T.F a (w * (k + C))) W (d * (k + e).choose e) := by
  classical
  have S0 : 0 < S.card := let ⟨β, h⟩ := fx ⊥ ⟨0, fun h m => T.w997767 0 h (bot_le (a := T.Γ 0) m)⟩
    let ⟨t, m, _⟩ := hS _ (h 1 (one_mem _)); Finset.card_pos.2 ⟨t, m⟩
  rcases lt_or_ge (Fintype.card τ) S.card with lt | ge
  · obtain ⟨I, p⟩ := rk
    exact ⟨1, 0, by omega, fun k => w787654 (T.w457948 a).w779923 (fun i => w146300 a.zero_le (Z.w357546 (I i))) (g := fun _ _ => 1) (fun _ => (T.w457948 a).w779923.w220534 1)
      fun P h v => funext fun q => p k _ (h q) fun y m => by simpa [ev, Subsingleton.elim q 0, Function.comp_def] using v y m⟩
  obtain ⟨r, w236842⟩ := w236842
  obtain ⟨B₁, s1, p1, w087246⟩ := tow (b := N + 4 * r) s0 (by omega) (w769968 (by omega) s0.1) w885309
  have w247127 : W ⊆ w557745 (T.Γ a) B₁ := l'.trans (w548684 le_rfl (w087246.trans (w548684 (T.anti w466947) w885309)))
  have w829584 := fun α => w236842 α _ _ (by omega) s1 (p1.trans l) w247127
  obtain ⟨H, h1, h2⟩ := w298207 s.1 (p1.trans l) w829584
  obtain ⟨β, hβ⟩ := fx H ⟨r, fun h m => w829584 h (h2 h m)⟩
  obtain ⟨r', l'⟩ := T.all β
  obtain ⟨J, w513829⟩ : ∃ J, J = N + 4 * r + 2 * r' := ⟨_, rfl⟩
  obtain ⟨B₂, s2, p2, w105579⟩ := tow (b := J + 2 * r) s1 (by omega) (w769968 (by omega) s1.1) w885309
  have w187560 : W ⊆ w557745 (T.Γ a) B₂ := w247127.trans (w548684 le_rfl (w105579.trans (w548684 (T.anti (by omega)) w885309)))
  have toH : ∀ r₀ ≤ r, ∀ δ ∈ T.w433119 r₀, (∀ x ∈ B₂, δ • x ∈ w557745 (T.Γ J) B₂) → δ ∈ H := fun r₀ e δ p q => h1 δ fun x m =>
    v481252 p (by omega) (fun x m => w548684 (T.anti (by omega)) (p2.trans w885309) (q x m)) x (w105579 m)
  have w348521 : T.Γ J ≤ H := fun γ p => toH 0 r.zero_le γ (T.w997767 _ _ p) fun x m => ⟨γ, p, x, m, rfl⟩
  have w173335 : T.Γ J ≤ T.Γ a ⊓ H := le_inf (T.anti (by omega)) w348521
  have ref : ∀ α : G, (∀ x ∈ B₁, α • x ∈ W) → ∃ γ ∈ T.Γ a, γ * α ∈ H ∧ ∀ x ∈ B₂, (γ * α) • x ∈ w557745 (T.Γ J) B₂ := fun α p =>
    let ⟨γ, u, v⟩ := (w383938 (a := a) (by omega) (w383938 (by omega) s2.1).1).2 _ r α _ s2 (w829584 α p) le_rfl fun x m =>
      w548684 le_rfl (w885309.trans w885309) (w187560 (p x (p2 m)))
    ⟨γ, u, toH _ (zero_add r).le _ (T.mul _ _ _ (T.w997767 _ _ u) _ (w829584 α p)) v, v⟩
  obtain ⟨C₁, lo⟩ := v388482 Z (H := (T.Γ 0).comap (MulAut.conj β).toMonoidHom ⊓ H) (Y := w557745 (T.Γ a ⊓ H) B₂) s2 (fun h m =>
    ⟨w829584 h (h2 h m.2), m.1, fun x q => by
      obtain ⟨γ, u, v, t⟩ := ref h (h2 h m.2)
      simpa [mul_smul] using w207126 (H := T.Γ a ⊓ H) (inv_mem ⟨u, (H.mul_mem_cancel_right m.2).1 v⟩) (w548684 w173335 w885309 (t x q))⟩)
    l' (by omega) le_rfl (w128120 Z (w654173 s2.1) (rk.mono w187560))
  obtain ⟨C₂, up⟩ := v645221 (a := a) Z.w579066 (by omega) (by omega) s2 w348521 fun δ p => toH 0 r.zero_le δ (T.w997767 _ _ p)
  have i0 := T.w344810 (fun h m => w829584 h (h2 h m)) J
  have w674330 := Subgroup.relIndex_mul_relIndex _ _ H w173335 inf_le_right
  have w399631 := Subgroup.relIndex_mul_relIndex _ _ H (le_inf (show _ ≤ (T.Γ 0).comap (MulAut.conj β).toMonoidHom from
    T.w391106 r' 0 J (by omega) β l') w348521) inf_le_right
  choose γ g1 g2 _ using fun i => ref (α i) fun x m => hα i x (p1 m)
  have w514551 := w466293 (right_ne_zero_of_mul (w674330 ▸ i0)) _ g2 fun i j u => inj i j (by
    simpa [mul_assoc] using (T.Γ a).mul_mem ((T.Γ a).mul_mem (inv_mem (g1 i)) u.1) (g1 j))
  have w532452 := (w147386 (K := (T.Γ 0).comap (MulAut.conj β).toMonoidHom) (S.image fun t => β⁻¹ * t * β) fun h m =>
    let ⟨t, u, v⟩ := hS _ (hβ h m); ⟨_, Finset.mem_image_of_mem _ u, by simpa [mul_assoc] using v⟩).2.trans Finset.card_image_le
  rw [Subgroup.inf_relIndex_right] at w399631
  have d0 := Nat.div_pos ge S0
  have d1 := Nat.lt_mul_div_succ (Fintype.card τ) S0
  have d2 := Nat.mul_div_le (Fintype.card τ) S.card
  generalize Fintype.card τ / S.card = d at *
  refine ⟨d, C₁ + C₂, by nlinarith, fun k => by_contra fun n => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos d0 (Nat.choose_pos (Nat.le_add_left e k))).ne'
  rw [hm, ← v171196, ← add_assoc, mul_add, mul_add] at n
  have w760360 := w450358 (lo k) (up _ m (w879698 n le_rfl (p2.trans (p1.trans l))))
  have w852352 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (w674330 ▸ i0))
  generalize (k + e).choose e = ch at *
  refine lt_irrefl _ (calc
    _ < (T.Γ J).relIndex (T.Γ a ⊓ H) * (m + 1) * S.card := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left m.lt_succ_self w852352) S0
    _ = (T.Γ J).relIndex (T.Γ a ⊓ H) * (S.card * d) * ch := by rw [← hm]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (((Nat.mul_le_mul_left _ (d2.trans w514551)).trans_eq (w674330.trans w399631.symm)).trans (Nat.mul_le_mul_left _ w532452))
    _ ≤ _ := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ w760360)
theorem w441847 {Y : Set A} {δ n : ℕ} {x : A} (c : T.w056596 a Y) (s' : T.w734571 N B) (m' : x ∈ B) (w466947 : a + 2 * r ≤ N) (rk : w879198 z B (e + 1))
    (gp : ∀ (R : Finset (Set A)) (d C : Set A → ℕ), (∀ i ∈ R, (T.w293545 a i = e ∧ Maximal (fun W => T.w734571 a W ∧ W ⊆ Y) i) ∧
      ∀ k, w112245 (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → ∑ i ∈ R, d i ≤ δ)
    (w236842 : ∀ (α : G) W, T.w734571 a W → α • x ∈ W → W ⊆ Y → w488775 T a W ∧ ¬ w879198 z W (e + 2)) (α : Fin n → G)
    (hα : ∀ j, α j ∈ T.w433119 r ∧ ∀ x ∈ B, α j • x ∈ Y) (inj : ∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') : n ≤ 2 * S.card * δ := by
  classical
  choose C c1 c2 using fun j => comp c (hα j).1 w466947 s' (hα j).2
  have w915672 := fun j => w236842 _ _ (c1 j).1.1 (c2 j _ m') (c1 j).1.2
  have w905775 : ∀ j, C j ⊆ w557745 (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ∧ T.w293545 a (C j) = e := fun j => by
    have o := w146900 s' (hα j).1 w466947
    obtain ⟨I, p⟩ := w194604 Z s' (hα j).1 (by omega) rk
    have u := (w863586 Z o).2 ⟨I, w839461 p fun x q => ⟨α j • x, w885309 (by simpa using q), (T.J (α j) x ^ w)⁻¹,
      funext fun _ => div_eq_inv_mul _ _⟩⟩
    have t : T.w293545 a (C j) ≤ e := not_lt.1 fun q => (w915672 j).2 ((w863586 Z (c1 j).1.1).1 q)
    have l : w557745 (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ⊆ C j :=
      Set.Subset.trans (w548684 le_rfl fun x q => w885309 (by simpa using c2 j _ q)) (w410016 (c1 j).1.1.1)
    have : w557745 (T.Γ a) {x | (α j)⁻¹ • x ∈ B} = C j := by_contra fun q =>
      (((T.n1 _ _ _ (T.w595371 _ _ _ _ _ (T.w457948 _).w457948.1).1).2.2.2.2 _ o).2 _ (c1 j).1.1 (l.ssubset_of_ne q)).not_ge (t.trans u)
    exact ⟨this.ge, t.antisymm (this ▸ u)⟩
  choose! D K w456038 w475049 using fun R (q : R ∈ Finset.univ.image C) => show ∃ D K, Fintype.card {j // C j = R} ≤ 2 * S.card * D ∧
      ∀ k, w112245 (T.F a (w * (k + K))) R (D * (k + e).choose e) by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
    obtain ⟨B₀, t1, t2, w823203⟩ := tow (c1 j).1.1 (by omega) (w991796 (T.inv _ _ (hα j).1) le_rfl s'.1) (w905775 j).1
    exact v498322 Z fx hS (c1 j).1.1 t1 (by omega) (fun x u => by simpa using c2 j _ (t2 u)) w823203 (w915672 j).1
      (fun j' : {j' // C j' = C j} => α j' * (α j)⁻¹) (fun j' x u => j'.2.subset (mul_smul (α j') _ x ▸ c2 j' _ (t2 u)))
      (fun _ _ u => Subtype.ext (inj _ _ (T.anti (Nat.zero_le _) (by simpa [mul_assoc] using u)))) ((w863586 Z (c1 j).1.1).1 (w905775 j).2.ge)
  calc n = _ := (Finset.card_fin n).symm.trans (Finset.card_eq_sum_card_image C _)
    _ ≤ ∑ R ∈ Finset.univ.image C, 2 * S.card * D R := Finset.sum_le_sum fun R q => (Fintype.card_subtype _).ge.trans (w456038 R q)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left _ (gp _ D K fun R q => ⟨?_, w475049 _ q⟩)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
      exact ⟨(w905775 j).2, c1 j⟩
theorem w682960 (w007793 : w584708) {d v : ℕ} {Δ ℓ : ℕ → ℕ} {U : ℕ → Subgroup G} {f : A → ℂ} {y : A}
    (gp : ∀ a (R : Finset (Set A)) (d C : Set A → ℕ) Y e δ, (∀ i ∈ R, T.w734571 a i ∧ i ⊆ Y ∧ (∀ j ∈ R, i ⊆ j → i = j) ∧
      ∀ k, w112245 (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → v593690 (T.F a) Y e δ → ∑ i ∈ R, d i ≤ e.factorial * (2 * w + 1) ^ e * δ)
    (top : ∀ a, T.w734571 a T.Ω ∧ T.w293545 a T.Ω = d ∧ v593690 (T.F a) T.Ω d (Δ a)) (w097175 : Monotone U) (ln : ∀ i, ∀ α ∈ U i, α ∈ T.w433119 (ℓ i))
    (hf : f ∈ T.F 0 v) (v0 : 0 < v) (w085608 : ∃ x ∈ T.Ω, f x ≠ 0) (hy : y ∈ T.Ω) (w684590 : ∀ α ∈ U (d + 1), f (α • y) = 0)
    (w236842 : ∀ (α : G) a W, T.w734571 a W → α • y ∈ W → W ≠ T.Ω → w488775 T a W) : ∃ i ≤ d, ∀ n (α : Fin n → G), (∀ j, α j ∈ U (i + 1)) →
      (∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') →
      n ≤ 2 * S.card * (d.factorial * (2 * w + 1) ^ d * (Δ (2 * ℓ i) * (v * w + 1) ^ d ^ 2)) := by
  obtain ⟨w381933, w512847⟩ : ∃ w381933 : ℕ → Set A, ∀ i, w381933 i = {x ∈ T.Ω | ∀ g ∈ (T.v276258 · v f) '' U i, g x = 0} := ⟨_, fun _ => rfl⟩
  have w622489 : ∀ i x, x ∈ w381933 i ↔ x ∈ T.Ω ∧ ∀ α ∈ U i, f (α • x) = 0 := fun i x => by
    rw [w512847]; exact and_congr_right fun m => Set.forall_mem_image.trans (forall₂_congr fun _ _ => w542096 m)
  have tm : ∀ i, (T.v276258 · v f) '' U i ⊆ T.F (2 * ℓ i) v := by rintro i _ ⟨α, p, rfl⟩; exact w090596 (ln i α p) (by omega) hf
  have zc : ∀ i, T.w056596 (2 * ℓ i) (w381933 i) := fun i => w844588.2 ⟨fun x m => ((w622489 i x).1 m).1, fun x m n => by_contra fun c =>
    n ((w512847 i).superset ⟨m, fun g p => by_contra fun q => c ⟨v, g, tm i p, fun x u => ((w512847 i).subset u).2 g p, q⟩⟩)⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ i e, P i e ↔ ∃ (α : G) (N : ℕ) (W : Set A), T.w734571 N W ∧ α • y ∈ W ∧ W ⊆ w381933 i ∧ w879198 z W (e + 1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have w644468 : ∀ i e, P i e → e ≤ d := fun i e p => let ⟨_, _, _, s, _, _, rk⟩ := (hP _ _).1 p
    ((w863586 Z (top 0).1).2 (rk.mono (w654173 s.1))).trans_eq (top 0).2.1
  obtain ⟨i, id, e, p1, p2⟩ : ∃ i ≤ d, ∃ e, P (i + 1) e ∧ ¬ P i (e + 1) := by_contra fun c => by
    push Not at c
    have : ∀ j i, i + j = d + 1 → P i j := fun j => by
      induction j with
      | zero =>
        rintro i (rfl : i = _)
        obtain ⟨C, u, t⟩ := ((T.n1 _ _ _ (T.w595371 _ _ _ _ _ (T.w457948 _).w457948.1).1).2.1 _ (zc _)).2.subset ((w622489 _ y).2 ⟨hy, w684590⟩)
        exact (hP _ _).2 ⟨1, _, C, u.1.1, by rwa [one_smul], u.1.2, (w863586 Z u.1.1).1 (Nat.zero_le _)⟩
      | succ j ih => exact fun i u => c i (by omega) j (ih _ (by omega))
    exact absurd (w644468 _ _ (this _ 0 (zero_add _))) (by omega)
  obtain ⟨β, N, W, s, m, l, rk⟩ := (hP _ _).1 p1
  obtain ⟨B, s', m', l1, w079641⟩ := w838192 (b := N + 2 * ℓ i + 2 * ℓ (i + 1)) s (by omega) m
  obtain ⟨t1, t2, w823203⟩ := top (2 * ℓ i)
  have w747348 := w007793 _ _ _ _ _ _ _ (T.w457948 (2 * ℓ i)) _ _ v w (Δ (2 * ℓ i)) e t1 (by rwa [← t2] at w823203) (tm i) v0 Z.w579066
    fun x q => let ⟨j, u⟩ := Z.ne x q; ⟨_, w146300 (Nat.zero_le _) (Z.w357546 j), u⟩
  rw [← w512847, show dim _ _ T.Ω = d from t2] at w747348
  refine ⟨i, id, fun n α hα => w441847 Z fx hS (zc i) s' m' (r := ℓ (i + 1)) (by omega) (w128120 Z (w654173 s'.1) (rk.mono w079641))
    (fun R D K h => (gp _ R D K _ e _ (fun C q => ⟨(h C q).1.2.1.1, Set.subset_sUnion_of_mem (h C q).1, fun C' q' =>
      (h C q).1.2.eq_of_le (h C' q').1.2.1, (h C q).2⟩) w747348).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.factorial_le (w644468 _ _ p1)) (Nat.pow_le_pow_right (by omega) (w644468 _ _ p1))))) (fun γ C u q t => ?_) α fun j =>
    ⟨ln _ _ (hα j), fun x q => (w622489 i _).2 ⟨T.mem _ _ (w654173 s'.1 q), fun γ u => ?_⟩⟩⟩
  · rw [← mul_smul] at q
    refine ⟨w236842 _ _ _ u q ?_, fun k => p2 ((hP _ _).2 ⟨_, _, C, u, q, t, k⟩)⟩
    rintro rfl
    obtain ⟨x, x1, w838305⟩ := w085608
    exact w838305 (by simpa using ((w622489 i x).1 (t x1)).2 1 (one_mem _))
  · rw [← mul_smul]; exact ((w622489 _ x).1 (l (l1 q))).2 _ (mul_mem (w097175 i.le_succ u) (hα j))
end w581521.w209888.w179553
