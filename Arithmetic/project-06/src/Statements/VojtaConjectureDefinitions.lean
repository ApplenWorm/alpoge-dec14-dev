import Statements.VojtaConjecture
import P.M11458

noncomputable section

set_option smartUnfolding false in
theorem w873921.w280367 : @VojtaConjecture.AbcStatement.tower = @w351061.w719260 := rfl

theorem w873921.w894859 : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials = @w439130.V.w121505.w350872 := by
  funext b
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials w439130.V.w121505.w350872
  rw [w873921.w280367]

theorem w873921.w673578 : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold = @w439130.V.w121505.w544595 := by
  funext b j
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold w439130.V.w121505.w544595
  rw [w873921.w280367]

set_option smartUnfolding false in
theorem w873921.w685450 :
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w439130.V.w618655.v992012 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w439130.V.w618655.w536890 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w439130.V.w618655.w854558 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.generatedField = @_root_.w439130.V.w618655.gen ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularAt.{0} = @_root_.w439130.V.w052580.w078076.{0} ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place = @_root_.w439130.v875870.w877358 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.norm = @_root_.w439130.v875870.w877358.norm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.logNorm = @_root_.w439130.v875870.w877358.w370835 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.bound = @_root_.w439130.v875870.w877358.bound ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.LiesOver = @_root_.w439130.v875870.w877358.v367619 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.IsPartOfParameters = @_root_.w439130.v875870.w184522 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.HasNormalCrossings = @_root_.w439130.v875870.w204718 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.factorial = @_root_.w439130.v875870.v038148 ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.weilTerm = @_root_.w439130.w197636.w225197 ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.logRoot = @_root_.w439130.w197636.w766765 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace w873921.w805913

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k) : _root_.w439130.v875870.w667230 k :=
  @_root_.w439130.v875870.w667230.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.Point F) : (var V).v294081 F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def w504903 {F : Type} [Field F] [Algebra k F] (P : (var V).v294081 F) : V.Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def w269440 (D : V.Divisor) : (var V).v211053 := ⟨D.eqn, D.locally⟩

def w168457 (l : V.LocalHeight) : (var V).w793149 := fun F _ _ _ P w => l F (w504903 P) w

def w147498 [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) : (var V).v420879 q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).v420879 q s) : V.Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.w817967, 𝒜.ne_zero, 𝒜.w891976, 𝒜.independent⟩

def w996675 [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g) :
    _root_.w439130.w197636.v999155 (w269440 K) (w269440 D) (w269440 A) g :=
  ⟨Δ.q, Δ.s, w147498 Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def w886183 [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.w439130.w197636.v999155 (w269440 K) (w269440 D) (w269440 A) g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem w551448 {D : V.Divisor} {l : V.LocalHeight} (h : D.IsWeilFunction l) : (w269440 D).w722998 (w168457 l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (w504903 P) w⟩

theorem w663284 [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : Δ.IsModulus e ε lK lD lA N) : (w996675 Δ).w556194 e ε (w168457 lK) (w168457 lD) (w168457 lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (w504903 P) w i, fun F _ _ _ P w i => h.2.1 F (w504903 P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (w504903 P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (w504903 P) hP⟩

theorem modOf [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : (w996675 Δ).w556194 e ε (w168457 lK) (w168457 lD) (w168457 lA) N) : Δ.IsModulus e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem w703992 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.w439130.w197636.w404103 G T) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨w965044⟩⟩, h⟩ := H k (var V) (w269440 K) (w269440 D) (w269440 A) hK hD hA
  refine ⟨⟨g₀, ⟨w886183 w965044⟩⟩, fun g Δ => ⟨(h g (w996675 Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (w996675 Δ)).2 ε hε (w168457 lK) (w168457 lD) (w168457 lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (w663284 hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (w551448 a) (w551448 b) (w551448 c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.w439130.w197636.w970003) : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, w617143, w020316, h2⟩ := H k (var V) (w269440 K) (w269440 D) (w269440 A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, w617143, w020316, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, w223984, y2, h3⟩ := h1 r
    refine ⟨Y, w223984, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (w168457 lK) (w168457 lD) (w168457 lA) (w551448 a) (w551448 b) (w551448 c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (w168457 lK) (w168457 lD) (w168457 lA) (w551448 a) (w551448 b) (w551448 c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end w873921.w805913

namespace w873921.w001456

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.w439130.v875870.w667230 k) : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k :=
  @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.w439130.v875870.w667230 k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.v294081 F) : (var V).Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def w504903 {F : Type} [Field F] [Algebra k F] (P : (var V).Point F) : V.v294081 F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def w269440 (D : V.v211053) : (var V).Divisor := ⟨D.eqn, D.locally⟩

def w168457 (l : V.w793149) : (var V).LocalHeight := fun F _ _ _ P w => l F (w504903 P) w

def w147498 [NumberField k] {q s : ℕ} (𝒜 : V.v420879 q s) : (var V).Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.w817967, 𝒜.ne_zero, 𝒜.w891976, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).Atlas q s) : V.v420879 q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def w996675 [NumberField k] {K D A : V.v211053} {g : ℕ} (Δ : _root_.w439130.w197636.v999155 K D A g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (w269440 K) (w269440 D) (w269440 A) g :=
  ⟨Δ.q, Δ.s, w147498 Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def w886183 [NumberField k] {K D A : V.v211053} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (w269440 K) (w269440 D) (w269440 A) g) :
    _root_.w439130.w197636.v999155 K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem w551448 {D : V.v211053} {l : V.w793149} (h : D.w722998 l) : (w269440 D).IsWeilFunction (w168457 l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (w504903 P) w⟩

theorem w663284 [NumberField k] {K D A : V.v211053} {g : ℕ} {Δ : _root_.w439130.w197636.v999155 K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.w793149} {N : ℕ+}
    (h : Δ.w556194 e ε lK lD lA N) : (w996675 Δ).IsModulus e ε (w168457 lK) (w168457 lD) (w168457 lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (w504903 P) w i, fun F _ _ _ P w i => h.2.1 F (w504903 P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (w504903 P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (w504903 P) hP⟩

theorem modOf [NumberField k] {K D A : V.v211053} {g : ℕ} {Δ : _root_.w439130.w197636.v999155 K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.w793149} {N : ℕ+}
    (h : (w996675 Δ).IsModulus e ε (w168457 lK) (w168457 lD) (w168457 lA) N) : Δ.w556194 e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem w703992 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T) :
    _root_.w439130.w197636.w404103 G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨w965044⟩⟩, h⟩ := H k (var V) (w269440 K) (w269440 D) (w269440 A) hK hD hA
  refine ⟨⟨g₀, ⟨w886183 w965044⟩⟩, fun g Δ => ⟨(h g (w996675 Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (w996675 Δ)).2 ε hε (w168457 lK) (w168457 lD) (w168457 lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (w663284 hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (w551448 a) (w551448 b) (w551448 c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees) : _root_.w439130.w197636.w970003 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, w617143, w020316, h2⟩ := H k (var V) (w269440 K) (w269440 D) (w269440 A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, w617143, w020316, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, w223984, y2, h3⟩ := h1 r
    refine ⟨Y, w223984, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (w168457 lK) (w168457 lD) (w168457 lA) (w551448 a) (w551448 b) (w551448 c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (w168457 lK) (w168457 lD) (w168457 lA) (w551448 a) (w551448 b) (w551448 c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end w873921.w001456

theorem w873921.inverse {k : Type} [Field k] :
    (∀ V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k, w873921.w001456.var (w873921.w805913.var V) = V) ∧
    (∀ V : _root_.w439130.v875870.w667230 k, w873921.w805913.var (w873921.w001456.var V) = V) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem w873921.iff : VojtaConjecture.Statement ↔
    (type_of% @w439130.w197636.w681323) ∧ (type_of% @w439130.w197636.w334699) := by
  unfold VojtaConjecture.Statement VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees
  rw [w873921.w894859, w873921.w673578]
  exact ⟨fun h => ⟨w873921.w001456.w703992 h.1, w873921.w001456.both h.2⟩,
    fun h => ⟨w873921.w805913.w703992 h.1, w873921.w805913.both h.2⟩⟩

end
