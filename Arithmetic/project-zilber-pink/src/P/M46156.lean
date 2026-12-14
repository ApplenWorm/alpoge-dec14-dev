import P.M55812

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.Y
open Matrix K A MvPowerSeries IsLocalRing
open w559729 (w179757 w860305 w433939 w939312 w835229 w384863 w318516 v165967 w769529 w449680)
open w990750 hiding w993321
open w933418 (w940399 v159054 v083616 w289150)
variable {D : w063846} {𝒞 : D.v410370} {p N M L : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {P Q U U' : w300491 e} {h : w427199 e.s.N e.K} {r : w682062 e.toLoc}
  {G k k' : w427199 e.s.N (w413510 1 e.W)} {c c' : w289150 e.w 𝒞 e.s 3} {y : w295602 D.n ℝ} {α β : w427199 D.n ℚ} {F F' : w387038 e}
theorem w484073 (w597550 : E.w102596 D) (f : w933418.Frame e.s y F) (q : F * v083616 α = F * v083616 β) : α = β := Matrix.ext fun i j =>
  sub_eq_zero.1 (congrFun (w597550 (fun i => α i j - β i j) fun y' m => funext fun l => Complex.ofReal_eq_zero.1 (congrFun (by
    rw [L.w801708, ← L.w108612]
    refine (f.2.2.1 _).1 (funext fun a => ?_) y' m
    simpa [mulVec, dotProduct, mul_apply, w581521.v337716, w729349, mul_sub, sub_eq_zero] using congrFun₂ q a j : w581521.v337716 _ = 0) l)) i)
theorem w245751 {a : w289150 e.w 𝒞 e.s L} {η g} (o : w933418.Over a c η g α) : w231902 e.H ⊤ g.1 ∧ w925180 e.H e.μ g.1 :=
  ⟨⟨⟨g.isUnit, fun x => by simpa [e.hH.2.1] using o.2.2.1 x⟩, fun _ _ _ => trivial⟩, fun i j l => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]; omega)⟩
theorem lift (m : c ∈ e.𝒜 3) (q : M.Coprime p) {x} (o : c.w662836 x y F) :
    ∃ a ∈ e.𝒜 (3 * M ^ 2), ∃ x' η g, (∃ F, a.w662836 x' y F) ∧ RingHom.comp x' η = x ∧ w933418.Over a c η g 1 :=
  e.w369873.w548916 1 M 1 y c m x F (Nat.coprime_one_left p) q
    (w089934 (Nat.pos_of_ne_zero fun z => (v387606 (p := p)).ne_one (by simpa [z] using q))) (w073508 (w238020 o)) ((w221738 y).symm ▸ o)
theorem w293067 (h3 : 3 < p) (q : M.Coprime p) {a : w289150 e.w 𝒞 e.s (3 * M)} {x₀ x z F₀ F₁} (u : v035323 P U) (w117922 : P.a ∈ w784683 D p 3)
    (w435535 : U.a ∈ w784683 D p 3) (w737203 : a.w662836 x₀ P.y F₀) (o : a.w662836 x y F₁) (n : w237649 x₀ x) (s : c.w662836 z y F) (s' : c.w662836 z U.y F') :
    ∃ γ ∈ D.w499190 3, U.y = v159054 (w430843 γ) y ∧ F' * v083616 (w430843 γ) = F ∧ w929197 (3 * M) (w342685 p (w430843 γ) * P.a) U.a := by
  obtain ⟨γ, g, v, w⟩ := ((c.fr _ _ _ s).2.2 _ _).1 s'
  obtain ⟨γ', g', v', w'⟩ := w694001 h3 u w957932.v419109 w957932.v419109 w117922 w435535 M
    (Nat.pos_of_ne_zero fun z => (v387606 (p := p)).ne_one (by simpa [z] using q)) q
  exact ⟨γ, g, v.trans (w149260 _ _).symm, (w743427 γ).symm ▸ w, w917721 (w003214 (fun _ => w367226 w117922)
    (w050328 e q g g' (w794951 e q (w507632 e q g (w679049 w737203 o n)) (w972745 (v ▸ v'))))) w'⟩
variable (E : w199358 e) (w603763 : w300258) {w005201 : w431382} (w356495 : w384032 w005201 e.toLoc) {w269100 : w594689} (fd : w977862 w269100 e)
include E w603763 w356495 fd
theorem v105279 {a : w289150 e.w 𝒞 e.s (3 * M)} (w845128 : a ∈ e.𝒜 _) (m : c ∈ e.𝒜 3) {η g f f'} (o : w933418.Over a c η g 1) (u : IsUnit h.det)
    (wn : w102026 p e.H e.μ ⊤ G) (t : w854281 c r P h G f k) (t' : w854281 a r P h G f' k')
    (q : (e.ι.comp (constantCoeff.comp f')).comp η = e.ι.comp (constantCoeff.comp f)) : f'.comp η = f ∧ k' = k * g.1.map f' := by
  have z := w603763 p 1 _ _ v387606 E.v204373 (w271016 E)
  have l := z.2.1 _ r.w857491.1
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k' = k₁ * g.1.map f' := ⟨_, (nonsing_inv_mul_cancel_right _ _ (w433939 (w179757 (w245751 o).1 f'))).symm⟩
  obtain ⟨φ', l', w747348, w583709, G₂, w462446, w810668⟩ := ((fd _ _ a w845128 c m η g 1 1 (Nat.coprime_one_left p) w150567 o _ f').1 _ G k₁ z.2.2.1 l).1 t'.1
  obtain ⟨⟨φ, l₀, a1, a2, G₁, a3, w560602⟩, F, s, w⟩ := t
  obtain ⟨F', s', w'⟩ := t'.2
  have s₁ := w233964 E.v371353 (Dvd.intro M rfl) o s'
  rw [q] at s₁
  rw [w, w823089 E.v371353 dvd_rfl s s₁, ← Matrix.mul_assoc] at w'
  have w₁ : h * w364621 e (k.map constantCoeff) * w364621 e ((g.1.map f').map constantCoeff) = h * w364621 e ((k₁ * g.1.map f').map constantCoeff) :=
    w337954 ((map_mul _ _ _).trans (w458016 s' w'))
  rw [Matrix.mul_assoc, ← map_mul, Matrix.map_mul] at w₁
  have w450000 := (w179757 (w179757 (w245751 o).1 f') constantCoeff).1.1.mul_right_cancel (w663732 (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel w₁))
  have q₀ : constantCoeff.comp (f'.comp η) = constantCoeff.comp f :=
    RingHom.ext fun x => Subtype.ext (Subtype.ext (congrArg Subtype.val (RingHom.congr_fun q x) :))
  have v := v337716 w603763 v387606 r.w857491.1
  have one := (E.K ⊤).v122109 (w219399 e m l₀) E.v592540 (constantCoeff.comp f)
  have := (w356495 ⊤ _ _ _ (w219399 e m l₀) _ _ _ r.φ₁ _ _ G _ r.w857491.1 (w933866 E w603763) (w501676 a3 _ v) wn (w179757 a1 _) (w796729 w560602 _ v)).unique
    (y₁ := (f'.comp η, k₁)) (y₂ := (f, k)) ⟨w747348, w583709, ⟨G₂, w280671 e (E.K ⊤) m l' l₀ z.2.2.1 l w462446, w810668⟩, 1, q₀.symm ▸ one,
      (Matrix.mul_one _).trans w450000.symm⟩ ⟨a1, a2, ⟨G₁, a3, w560602⟩, 1, one, Matrix.mul_one _⟩
  exact ⟨congrArg Prod.fst this, congrArg (·.2 * g.1.map f') this⟩
theorem v538031 {w967084 : w167394} (rc : w977862 w967084 e) {w756910 : w531988} (w344810 : w977862 w756910 e) {w436895 : w433442} (w794211 : w977862 w436895 e) (ψ : w473265 e) (𝔟 : w691908 r N)
    (q : M.Coprime p) (st : 𝔟.v568754 P Q) (w117922 : P.a ∈ w784683 D p 3) (w634411 : Q.a ∈ w784683 D p 3) (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {f f'}
    (pr : Pair p e.H e.μ ⊤ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (w684781 r.φ₁ 𝔟.G 𝔟.Γ N))
    (t : w854281 c r P 𝔟.h 𝔟.G f k) (t' : w854281 c' r Q (e.w539019 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) f' k') {j d : ℕ}
    (w613781 : r.w875754 ⊤ j (w684781 r.φ₁ 𝔟.G 𝔟.Γ N)) (le : 2 * j ≤ d) {i : w413510 1 e.W →+* r.A d} {u π : r.A d} (hi : (r.A d).subtype.comp i = r.ι)
    (hu : u.1 = p * r.τ⁻¹.1 ^ d) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : w544874 p (Ideal.span {u}) π) {x Y}
    (w457948 : v974137 (Ideal.span {π}) (i.comp f') x) (ty : w964814 c' (Ideal.span {u}) (i.comp f') x Y)
    (fl : w925180 e.H e.μ (Y * (k'⁻¹ * w684781 r.φ₁ 𝔟.G 𝔟.Γ N * k).map i)) {s ev} (v : r.w820043 d s ev)
    (n : v974137 (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i)) (n' : ev π ∈ Ideal.span {s}) (w484899 : v035323 P U) (w105796 : v035323 Q U')
    (w435535 : U.a ∈ w784683 D p 3) (w497641 : U'.a ∈ w784683 D p 3) (o : c.w662836 (ev.comp (i.comp f)) U.y F) (o' : c'.w662836 (ev.comp x) U'.y F') :
    ∃ α, w940399 D D (p ^ (2 * N)) α ∧ U'.y = v159054 α U.y ∧ w929197 (3 * M ^ 2) (w342685 p α * U.a) U'.a ∧
      (p : ℂ) ^ (2 * N) • (F' * v083616 α) = w321856 e ((Y * (k'⁻¹ * w684781 r.φ₁ 𝔟.G 𝔟.Γ N * k).map i).map ev) * F := by
  have h3 := E.v371353
  have w105579 := q.pow_left 2
  have un : ∀ {P : w300491 e} {h b}, w196953 P h b → IsUnit h.det := fun {_ h _} ⟨k, _, _, w⟩ => isUnit_of_mul_isUnit_left (det_mul h k ▸ w884060 w.1)
  obtain ⟨a, w845128, _, η, g, ⟨_, s1⟩, s2, w628036⟩ := t.2.elim fun _ w => lift m q w.1
  obtain ⟨a', ma', _, η', g', ⟨_, s1'⟩, s2', w370869⟩ := t'.2.elim fun _ w => lift m' q w.1
  obtain ⟨_, _, rfl, rfl, -, -, -, -, f₁, _, f₂, _, rfl, rfl, t₁, t₂, w265582⟩ := rc r ψ N 𝔟 M P Q q st.1 (st.2.2 M q) w117922 w634411 a w845128 a' ma' _ _ _ _ s1 s1'
  obtain ⟨rfl, rfl⟩ := v105279 E w603763 w356495 fd w845128 m w628036 (un st.1) pr.wn.1 t t₁ s2
  obtain ⟨rfl, rfl⟩ := v105279 E w603763 w356495 fd ma' m' w370869 (un st.2.1) pr.wn.2 t' t₂ s2'
  obtain ⟨⟨_, -, a1, -⟩, -⟩ := t
  obtain ⟨⟨φ, l, a2, -⟩, -⟩ := t'
  obtain ⟨x', Y', md', ty', w454102, w881442⟩ := w344810 r ψ _ w105579 a w845128 a' ma' N _ _ _ _ _ _ j d w265582 pr.up (by
    rintro _ (rfl | rfl)
    exacts [t₁.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩, t₂.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩]) w613781 le i u π hi hu hπ
  have w412269 := fun {A : Type} [CommRing A] (x : a.R →+* A) => w179757 (w245751 w628036).1 x
  have w721150 := fun {A : Type} [CommRing A] (x : a'.R →+* A) => w179757 (w245751 w370869).1 x
  have f1 := (((w794211 _ N a w845128 a' ma' _ _ _ _ _ _).2 w454102).2.1 r.w318654.1).2
  have w510753 := w499337 pd.1 (w049925 pr.up i)
  generalize w684781 r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  generalize hΘ : Y' * ((k' * g'.1.map f₂)⁻¹ * Γ * (k * g.1.map f₁)).map i = Θ at f1 w881442
  have e1 : g'.1.map x' * Y' * g'⁻¹.1.map (i.comp f₂) * (k'⁻¹ * Γ * k).map i = g'.1.map x' * Θ * (g.1.map (i.comp f₁))⁻¹ := by
    rw [← hΘ, Matrix.mul_inv_rev, ← w769529 (w433939 (w245751 w370869).1), coe_units_inv]
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [show (g.1.map f₁).map i = g.1.map (i.comp f₁) from rfl, v754230 (w412269 _), Matrix.mul_one]
    rfl
  obtain ⟨rfl, rfl⟩ := v584265 (E.K ⊤) (w219399 e m' l) pd w457948 (fun w => md' (η' w)) (ty φ)
    ((fd _ _ a' ma' c' m' η' g' 1 1 (Nat.coprime_one_left p) w150567 w370869 _ _).2 _ _ _ _ pd md' ty' φ) fl
    (e1 ▸ w318516 (w318516 (w384863 (w245751 w370869).2 _) fun a b l => Subtype.ext (f1 a b l)) (v165967 (w384863 (w245751 w628036).2 _) (w433939 (w412269 _)))) (by
      rw [Matrix.map_mul, Matrix.map_mul, det_mul, det_mul]
      exact ((w433939 (w179757 (w860305 a2) i)).isRegular.mul w510753).mul (w433939 (w179757 a1 i)).isRegular)
  obtain ⟨α, y, hk, cg, F₁, F₂, o₁, o₂, w⟩ := w881442 s ev v
  obtain ⟨γ, g1, w223984, w247127, c1⟩ := w293067 h3 w105579 w484899 w117922 w435535 s1 o₁ (w078764.1 (v864520 v.1 fun w => n (f₁ w))) (w233964 h3 (Dvd.intro _ rfl) w628036 o₁) o
  obtain ⟨γ', g2, y2, w187560, c2⟩ := w293067 h3 w105579 w105796 w634411 w497641 s1' o₂ (w078764.1 (v864520 v.1 (w141780 (fun w => n (f₂ w)) (w445489 ev md' n'))))
    (w233964 h3 (Dvd.intro _ rfl) w370869 o₂) o'
  have w731638 := w316940 g1
  refine ⟨w430843 γ' * (α * (w430843 γ)⁻¹), by simpa using w138600 (w316940 g2) (w138600 hk (w991288 w731638)),
    by rw [y2, w223984, ← w354353, ← w354353, Matrix.mul_assoc, Matrix.mul_assoc, w840396 w731638, Matrix.mul_one], ?_, ?_⟩
  · have w915672 := w769196 (fun _ => w719297 γ⁻¹) (w125699 c1)
    have w905775 := w003214 (fun _ => w367226 w117922) cg
    rw [w642816] at w915672
    rw [mul_assoc, w994853 h3 w117922.1, mul_one] at w905775
    rw [w439922, w439922, w002485, mul_assoc, mul_assoc]
    exact w917721 (w769196 (fun _ => w719297 γ') (w917721 (w769196 (fun b => (w206640.1 cg b).w471698 (w968726 b _)
      (w367226 (w459576 w634411 (w520097 h3 w117922)))) w915672) w905775)) c2
  rw [e1, ← Matrix.mul_one F, ← w233892 w731638, ← Matrix.mul_assoc F, w247127, w728465, w728465, ← Matrix.mul_assoc F', w187560, Matrix.mul_assoc,
    ← Matrix.mul_assoc F₂, ← Matrix.mul_smul, ← Matrix.smul_mul, w, ← Matrix.mul_assoc (w321856 e _), ← Matrix.mul_assoc (w321856 e _),
    show (g.1.map (ev.comp (i.comp f₁))).map e.w.V.subtype = w321856 e ((g.1.map (i.comp f₁)).map ev) from rfl, ← map_mul,
    ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (w433939 (w412269 _)), Matrix.map_mul, map_mul]
  simp only [Matrix.mul_assoc]
  rfl

end w581521.w380013.Y
