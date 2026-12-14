module
public import P.M01369
public import P.M31654
public import P.M41762
public import P.M60464
public import P.M21692
public import P.M83127
public import P.M83537
public import P.M22658
public import P.M93788

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

private def w616086 (r m : ℕ) : ℕ := 4 * (r * m + 1) - 1

private def w737811 (g r m : ℕ) : ℕ := 3 * m + 2 + (8 * g - 8) * m * (r * m + 1)

private def w172556 (m : ℕ) : ℕ := 4 * m + 2

private def w260207 (r m e : ℕ) : ℕ := w172556 m + (e + 1) * w616086 r m

private def w633834 (g r m e : ℕ) : ℕ := 4 * w737811 g r m - w172556 m - w260207 r m e

private theorem w059782 {g r m e : ℕ} (he : e < (8 * g - 8) * m) :
    4 * m + 4 ≤ w633834 g r m e ∧
      w633834 g r m e + w172556 m + w260207 r m e = 4 * w737811 g r m := by
  unfold w633834 w260207 w172556 w737811 w616086
  have h1 : (e + 1) * (4 * (r * m + 1) - 1) ≤ (8 * g - 8) * m * (4 * (r * m + 1) - 1) :=
    Nat.mul_le_mul_right _ he
  have h2 : 4 * ((8 * g - 8) * m * (r * m + 1)) =
      (8 * g - 8) * m * (4 * (r * m + 1) - 1) + (8 * g - 8) * m := by
    rw [show 4 * (r * m + 1) - 1 = 4 * (r * m) + 3 by omega]
    ring
  generalize (e + 1) * (4 * (r * m + 1) - 1) = a at h1 ⊢
  generalize (8 * g - 8) * m * (4 * (r * m + 1) - 1) = b at h1 h2 ⊢
  generalize (8 * g - 8) * m * (r * m + 1) = c at h2 ⊢
  omega

private abbrev w241677 (g : ℕ) (Γ : Type) (r m : ℕ) : Type :=
  (Γ × Fin 3) ⊕ w962455 g ⊕ (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m))

private def w603778 {g : ℕ} {Γ : Type} {r m : ℕ} : w241677 g Γ r m → ℕ
  | .inl _ => 4
  | .inr (.inl i) => i.1.1
  | .inr (.inr (.inl _)) => 40
  | .inr (.inr (.inr (.inl _))) => w616086 r m
  | .inr (.inr (.inr (.inr (.inl _)))) => 4 * w737811 g r m
  | .inr (.inr (.inr (.inr (.inr (j, _, e))))) => ![w172556 m, w260207 r m e, w633834 g r m e] j

private theorem w218906 {g : ℕ} {Γ : Type} {r m : ℕ} (t : w241677 g Γ r m) : 0 < w603778 t := by
  rcases t with _ | i | _ | _ | _ | ⟨j, i, e⟩
  · simp [w603778]
  · exact lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1
  · simp [w603778]
  · simp only [w603778, w616086]; omega
  · simp only [w603778, w737811]; omega
  · have := (w059782 (r := r) e.2).1
    fin_cases j <;> simp [w603778, w172556, w260207]
    omega

theorem w126117 {g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ] (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) :
    ∃ (w380327 : Type) (_ : Fintype w380327) (wt : w380327 → ℕ) (w123263 : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → w380327)
      (w778034 : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → w380327) (w569330 : ∀ j, wt (inf j) = 40)
      (β : w609803 ⟨g, hg, Γ, base, w380327, wt, w123263, sec, w778034, inf, w569330⟩) (basis : w962455 g → w380327)
      (w028586 : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        w119141.w026923 ⟨⟨g, hg, Γ, base, w380327, wt, w123263, sec, w778034, inf, w569330⟩, β, basis, w028586⟩ := by
  classical
  let σ : v088177 := ⟨g, hg, Γ, base, w241677 g Γ r m, w603778, w218906, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : w609803 σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := w737811 g r m
      eta := .inr (.inr (.inr (.inl ())))
      w755674 := by change w616086 r m + 1 = _; unfold w616086; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      w935412 := fun _ _ => rfl
      w610401 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      w043399 := fun _ => rfl
      w129921 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      w005716 := fun _ e => (w059782 e.2).2 }
  have aux : ∀ l, β.w776222 l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  refine ⟨σ.w380327, σ.w655761, σ.wt, σ.w123263, σ.s, σ.w778034, σ.inf, σ.w569330, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (w059782 e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

theorem w194980.w446726 {g d : ℕ} (hg : 2 ≤ g) {X : w194980 g d} (hX : X.w848576 (w256659 g)) {J : ℝ}
    {e : Fin (w738265 g d) → X.K} (he : X.v162710 J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ la la' : w566519 g d, X.w985465 e (X.place l hl) la la' ∧ (∃ G, X.w889952 e la G) ∧
      ∃ G, X.w889952 e la' G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have w926297 := (X.place l hl).good
  have w842380 : ∀ a, (X.place l hl).reduction.w966935 X.F X.x (X.place l hl).coord 4 (e a) := fun a => by
    show e a ∈ X.v922057 l hl 4
    rw [← he.w867077 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have hgen : ∀ f, (X.place l hl).reduction.w966935 X.F X.x (X.place l hl).coord 4 f →
      ∃ c : Fin (w738265 g d) → X.F, (∀ i, algebraMap X.F X.L (c i) ∈ (X.place l hl).reduction.W) ∧
        f = ∑ i, c i • e i := by
    intro f hf
    have hf' : f ∈ X.v922057 l hl 4 := hf
    rw [← he.w867077 l hl] at hf'
    obtain ⟨c, hc, rfl⟩ := hf'
    exact ⟨c, fun a => ((X.place l hl).liesOver _).2 (hc a), rfl⟩
  have hg2 : 2 ≤ w236986 X.v911682 X.L := by rw [X.w858492]; exact hg
  have w477261 := w926297.w211373 hx hz (n := 4) (by norm_num) hg2 w842380 hgen
  have hgb : w236986 (X.place l hl).w116844 (X.place l hl).w525114 = g := w926297.w858492.symm.trans X.w858492
  have hA : (((4 : ℕ) : ℤ) • w963748 (X.place l hl).w116844
      ((X.place l hl).reduction.v711957 (algebraMap X.K X.L (X.place l hl).coord))).degree = (8 * g - 8 : ℕ) := by
    have hd := (w408814 hz.w584032).1
    rw [hgb] at hd
    rw [map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hg' : 2 * w236986 (X.place l hl).w116844 (X.place l hl).w525114 + 1 ≤ 8 * g - 8 := by rw [hgb]; omega
  obtain ⟨la, la', G, G', hG, hG', -, w365556, -⟩ :=
    w648506 hA hg' (w194980.w399794 hX hl) le_rfl w477261
  exact ⟨la, la', ⟨_, G, G', fun _ => rfl, hG, hG', w365556⟩,
    w194980.w367995 he hl hG, w194980.w367995 he hl hG'⟩

theorem w431147 {g d : ℕ} (hg : 2 ≤ g) {δ : ℝ}
    (h : ∀ (s : w119141), s.σ.g = g → s.w026923 → ∀ (Ω : Type) (V : w936449 s d Ω),
      ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).v377743 (δ * V.J o))
    {Ω : Type} (X : Ω → w194980 g d) (J : Ω → ℝ) (e : ∀ o, Fin (w738265 g d) → (X o).K)
    (hX : ∀ o, (X o).w848576 (w256659 g)) (w513829 : ∀ o, (X o).size ≤ J o) (he : ∀ o, (X o).v162710 (J o) (e o)) :
    ∃ ρ > (0 : ℝ), ∀ o, (X o).size ≤ ρ * J o → (X o).v377743 (δ * J o) := by
  classical
  have w632629 : ∀ o, 0 ≤ J o := fun o => zero_le_one.trans ((X o).w985024.trans (w513829 o))
  have hcov : ∀ o, ∃ (la la' : w566519 g d) (G G' : (X o).F[X][Y]), (X o).w889952 (e o) la G ∧
      (X o).w889952 (e o) la' G' ∧ (X o).v665085 (e o) la la' G G' ∧
      ∀ P : v921748 (X o).v911682 (X o).L,
        P.v121985 (algebraMap (X o).K (X o).L (w816767 (e o) la 0)) + (X o).w692453 P ≤ 1 :=
    fun o => w194980.w549987 hg le_rfl (he o).span_eq
  choose la la' G G' hG hG' hC hS using hcov
  let γ : Ω → Fin 2 ⊕ w566519 g d → w566519 g d := fun o => Sum.elim ![la o, la' o]
    fun ga => if ∃ G, (X o).w889952 (e o) ga G then ga else la o
  have hγ : ∀ o c, ∃ G, (X o).w889952 (e o) (γ o c) G := by
    intro o c
    rcases c with b | ga
    · fin_cases b
      · exact ⟨_, hG o⟩
      · exact ⟨_, hG' o⟩
    · by_cases h : ∃ G, (X o).w889952 (e o) ga G
      · simp [γ, h]
      · simpa [γ, h] using (⟨_, hG o⟩ : ∃ G, (X o).w889952 (e o) (la o) G)
  let w479701 : ∀ o, Fin (2 * (8 * g - 8) ^ 2 + 2) → (X o).F := fun o =>
    Fin.append (w128588 (2 * (8 * g - 8) ^ 2)
      (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) (G o)))) ![0, 1]
  let key : Ω → (Fin 2 ⊕ w566519 g d → w566519 g d) ×
      (Fin (2 * (8 * g - 8) ^ 2 + 2) → Fin (2 * (8 * g - 8) ^ 2 + 2) → Prop) :=
    fun o => (γ o, fun i j => w479701 o i = w479701 o j)
  refine w751304 key (P := fun ρ o => (X o).size ≤ ρ * J o → (X o).v377743 (δ * J o))
    (fun ρ ρ' o _ hle hP hs => hP (hs.trans (mul_le_mul_of_nonneg_right hle (w632629 o)))) ?_
  rintro ⟨γ₀, w427780⟩
  by_cases w713276 : ∃ o, key o = (γ₀, w427780)
  swap
  · exact ⟨1, one_pos, fun o ho => (w713276 ⟨o, ho⟩).elim⟩
  obtain ⟨w737203, w868186⟩ := w713276
  obtain ⟨r, first, w623877⟩ := w702079 w427780
  have w854569 : ∀ o, key o = (γ₀, w427780) → γ o = γ₀ := fun o ho => congrArg Prod.fst ho
  have hpat : ∀ o, key o = (γ₀, w427780) → ∀ i j, w427780 i j ↔ w479701 o i = w479701 o j := fun o ho i j => by
    have h2 := congrArg Prod.snd ho
    simp only [key] at h2
    rw [← h2]
  have w367731 : 2 ≤ r := by
    obtain ⟨-, w264725⟩ := w623877 _ (w479701 w737203) (hpat w737203 w868186)
    obtain ⟨k₀, hk₀⟩ := w264725 (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := w264725 (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h => by
      rw [h, hk₁] at hk₀
      simp [w479701] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  obtain ⟨w380327, _, wt, w123263, sec, w778034, inf, w569330, β, basis, w028586, w795875, w675720, w559697⟩ :=
    w126117 hg (Fin 2 ⊕ w566519 g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial (Nat.factorial_pos _)
  let s : w119141 := ⟨⟨g, hg, Fin 2 ⊕ w566519 g d, Sum.inl, w380327, wt, w123263, sec, w778034, inf, w569330⟩, β, basis,
    w028586⟩
  have w003287 : ∀ o : {o // key o = (γ₀, w427780)}, ∃ C : w433795 (s := s) γ₀ (X o.1) (e o.1),
      C.π = w850227 (2 * (8 * g - 8) ^ 2) (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) (G o.1))) ∧
        C.a = fun k => w479701 o.1 (first (Fin.cast w795875 k)) := by
    rintro ⟨o, ho⟩
    obtain ⟨hinj, w264725⟩ := w623877 _ (w479701 o) (hpat o ho)
    suffices H : ∀ γ', γ o = γ' → ∃ C : w433795 (s := s) γ' (X o) (e o),
        C.π = w850227 (2 * (8 * g - 8) ^ 2) (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) (G o))) ∧
          C.a = fun k => w479701 o (first (Fin.cast w795875 k)) from H γ₀ (w854569 o ho)
    rintro _ rfl
    refine w194980.w321396 (s := s) (γ o) (hγ o) (hG o) (hG' o) (hC o) (hS o) w675720 (w795875 ▸ w367731)
      (hinj.comp (Fin.cast_injective w795875)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := w264725 (Fin.castAdd 2 i)
      refine ⟨Fin.cast w795875.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := w194980.w446726 hg (hX o) (he o) hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  choose C w029070 w775492 using w003287
  obtain ⟨w929335, -, -, w075897⟩ := w969739 (X := fun o : {o // key o = (γ₀, w427780)} => X o.1)
    (J := fun o => J o.1) (e := fun o => e o.1) (la := γ₀ (Sum.inl 0)) hg (fun o => (he o.1).tov047965)
    (fun o => by have h := hγ o.1 (Sum.inl 0); rw [w854569 o.1 o.2] at h; exact h)
  have w039175 : ∀ o : {o // key o = (γ₀, w427780)}, G o.1 = w929335.map (mapRingHom (w314732.v080867 o)) := fun o => by
    have h' : (X o.1).w889952 (e o.1) (γ o.1 (Sum.inl 0)) (G o.1) := hG o.1
    rw [w854569 o.1 o.2] at h'
    exact h'.w342427.v633342 (w075897 o).w342427
  have hBc : ∀ i, (fun o : {o // key o = (γ₀, w427780)} =>
      (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) (G o.1))).coeff i) ∈
        w314732 (fun o : {o // key o = (γ₀, w427780)} => (X o.1).F) (fun o => J o.1) := fun i => by
    convert w314732.w656005 (w650994 (8 * g - 8) w929335) (2 * (8 * g - 8) ^ 2) i using 1
    funext o
    rw [w039175 o, w274582]
  obtain ⟨w146873, hvb⟩ := w314732.w252100
    (fun o : {o // key o = (γ₀, w427780)} => w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) (G o.1)))
    (fun o => ((hG o.1).w938620 hg).1) (fun o => ((hG o.1).w938620 hg).2) hBc
  let V : w936449 s d {o // key o = (γ₀, w427780)} :=
    { w623496 := γ₀
      X := fun o => X o.1
      J := fun o => J o.1
      e := fun o => e o.1
      C := C
      size_le := fun o => w513829 o.1
      admissible := fun o => he o.1
      w949280 := fun i => by
        have h : (fun o => (C o).π.coeff i) = fun o : {o // key o = (γ₀, w427780)} =>
            (w850227 (2 * (8 * g - 8) ^ 2) (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) (G o.1)))).coeff i :=
          funext fun o => by rw [w029070 o]
        rw [h]
        exact w146873 i
      w070338 := fun k => by
        have h : (fun o => (C o).a k) = fun o : {o // key o = (γ₀, w427780)} => w479701 o.1 (first (Fin.cast w795875 k)) :=
          funext fun o => by rw [w775492 o]
        rw [h]
        generalize first (Fin.cast w795875 k) = j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [w479701] using hvb i
        · fin_cases i
          · show (fun o : {o // key o = (γ₀, w427780)} => w479701 o.1 (Fin.natAdd _ 0)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, w427780)} => w479701 o.1 (Fin.natAdd _ 0)) = 0 from
              funext fun o => by simp [w479701]]
            exact zero_mem _
          · show (fun o : {o // key o = (γ₀, w427780)} => w479701 o.1 (Fin.natAdd _ 1)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, w427780)} => w479701 o.1 (Fin.natAdd _ 1)) = 1 from
              funext fun o => by simp [w479701]]
            exact one_mem _ }
  obtain ⟨ρ, hρ, hV⟩ := h s rfl w559697 _ V
  exact ⟨ρ, hρ, fun o ho => hV ⟨o, ho⟩⟩

end w439130.w250134
