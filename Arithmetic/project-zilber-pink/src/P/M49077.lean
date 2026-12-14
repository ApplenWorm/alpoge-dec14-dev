import P.M72331

set_option autoImplicit false
noncomputable section
namespace w399838.C.J
open Matrix w581521 w581521.w704916
open K (w219439 w975141 w601798 o097893)
open w397618 (w534253 w057085 Is w340002)
open w933418 (v083616)
open M (w594299 v132643 v893965 w467740 v785579)
variable {F : ℕ → ℕ} (H : w947202 F) {T : w534253} {D : w063846} {o : w057085 T D} {m : T.w558391} {K : w240050.w151962 D} {μ : w018474 K} {ψ : T.F →+* μ.M} (w265582 : w758121 μ o m ψ)
  {n N R : ℕ} {a : w688233 m n} {c : w704916.v405338 μ n} (hc : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) {x ξ : T.X} {ε : T.F →+* ℂ}
  {g : T.G} {π : T.F →+* T.F} {π' : μ.M ≃ₐ[ℂ] μ.M} (pl : μ.w209100 (o.mat g) π') (w126443 : ∀ f, ψ (π f) = π' (ψ f))
  {κ : w689164 n → w689164 n → T.F} {j : Matrix (w689164 n) (Fin N) T.F} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} {I : w529675 (w689164 n) n N}
variable (I w b) in
def w236689 : Prop := (I.w733626 = fun i u u' => v489123 u' = i :: v489123 u ∧ u'.2 = u.2) ∧ (I.z = fun b => (fun _ => none, b)) ∧
  ∀ k, v489123 (I.β k) = w k ∧ (I.β k).2 = b k
theorem w422585 (h : ∀ i, (w i).length ≤ 2) (b : Fin N → Fin n) : ∃ I, w236689 w b I := by
  choose β h1 h2 using fun k => w387752 (w k) (Nat.le_succ_of_le (h k)) (b k)
  choose w920593 h3 h4 using fun l k => w387752 (l :: w k) (Nat.succ_le_succ (h k)) (b k)
  exact ⟨⟨_, _, β, w920593, fun l k => show v489123 (w920593 l k) = l :: v489123 (β k) ∧ (w920593 l k).2 = (β k).2 by rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩⟩,
    rfl, rfl, fun k => ⟨h1 k, h2 k⟩⟩
include hc w126443 in
theorem v284890 {Γ e} : w647678 I (fun o => (j.map (v023515 π a.d o)).map ψ) (ψ ∘ w349351 a.d κ (π ∘ a.t)) Γ e ↔
    w647678 I (fun o => (j.map ψ).map (v023515 π'.toRingHom (fun i => (c.δ i).restrictScalars ℤ) o))
      (w349351 (fun i => (c.δ i).restrictScalars ℤ) ((of κ).map ψ) fun b => π' (c.t b)) Γ e := by
  refine iff_of_eq (congrArg₂ (w647678 I · · Γ e) (funext fun o => Matrix.ext fun u i => ?_) (funext fun i => ?_))
  · rcases o with (_ | _) | l
    exacts [rfl, w126443 _, (hc l).2 _]
  · rcases i with ⟨_ | l, u, v⟩ | ⟨p, l⟩
    exacts [rfl, (hc l).2 _, ((hc l).2 _).trans (congrArg (c.δ l) ((w126443 _).trans (congrArg π' (hc p).1)))]
include hc pl w126443 in
theorem w399586 (wi : w236689 w b I) {V : Matrix (Fin N) (Fin D.n) μ.M} {W : Matrix (Fin D.n) (Fin N) μ.M}
    (w957165 : j.map ψ * V = of fun u => c.row (v489123 u) u.2) (w285451 : V * W = 1) (hκ : ∀ u, (π' ∘ c.row (v489123 u) u.2) ᵥ*
      (v083616 (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (v489123 v) v.2) :
    ∃ Γ e, w647678 I (fun o => (j.map (v023515 π a.d o)).map ψ) (ψ ∘ w349351 a.d κ (π ∘ a.t)) Γ e := by
  have k : ∀ u, (π' ∘ c.row (v489123 u) u.2) ᵥ* (v083616 (o.mat g)).map (algebraMap ℂ μ.M) =
      ((of κ).map ψ * of fun u : w689164 n => c.row (v489123 u) u.2) u := fun u =>
    (hκ u).trans (vecMul_eq_sum ((of κ).map ψ u) (of fun u : w689164 n => c.row (v489123 u) u.2)).symm
  have w595371 := fun u => (k u).symm.trans (P.w831363 c (P.w653165 g) pl (v489123 u) u.2).symm
  simp only [v284890 hc w126443]
  refine w098801 (g := (v083616 (o.mat g)).map (algebraMap ℂ μ.M)) w957165 w285451 (fun i u u' h => ?_) (funext k) (fun p => ?_) fun i r => ?_
  · rw [wi.1] at h
    change c.δ i ∘ c.row (v489123 u) u.2 = c.row (v489123 u') u'.2
    rw [h.1, h.2]
    rfl
  · rw [w595371, wi.2.1]
    exact P.w263722 (c := c) (c' := P.pull c (P.w653165 g) pl) p
  · refine (congrArg (c.δ i ∘ ·) (w595371 (I.β r))).trans ((P.w789814 (c := P.pull c (P.w653165 g) pl) (c' := c) i _).trans
      (Finset.sum_congr rfl fun l _ => ?_))
    have h := I.h l r
    rw [wi.1] at h
    rw [w595371, h.1, h.2]
    rfl
include w265582 hc pl w126443 in
theorem v570701 (w520274 : w121271) (wi : w236689 w b I) (iso : D.v463352 D (o.mat g)) (w962180 : w625294 D (o.mat g) (o.pr x)) (w510753 : c.w799124 (o.pr x)) (hx : a.w231743 x)
    (w136914 : ∀ f z, Val m.Γ x f z → w639445 (ψ f)) (w685753 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) {v : Matrix (w689164 n) (Fin N) ℂ}
    (w573381 : ∀ u i, Val m.Γ x (j u i) (v u i)) (w321856 : w189078 I v) (q : Qq I (fun o => (j.map (v023515 π a.d o)).map ε, ε ∘ w349351 a.d κ (π ∘ a.t))) :
    ∃ Z : w427199 N T.F, Z * j.submatrix I.β id = 1 ∧ ((j * Z).map ψ * of fun i => c.row (w i) (b i)) = of fun u => c.row (v489123 u) u.2 := by
  have w641158 : ∀ f z, Val ⊥ x f z → Val ⊥ x (π f) z := fun f z h => by
    rw [w265582.val] at h ⊢
    have k := (pl (ψ f)).2 _ w510753.1
    rw [w962180.1] at k
    rw [w126443]
    exact ⟨k.1.2 h.1, (k.2 (k.1.2 h.1)).trans h.2⟩
  have w165790 : ∀ i f, (∃ z, Val ⊥ x f z) → ∃ z, Val ⊥ x (a.d i f) z := fun i f ⟨z, h⟩ =>
    ⟨_, (w265582.val _ _ _).2 ⟨(hc i).2 f ▸ (w510753.2 i).2 _ ((w265582.val _ _ _).1 h).1, rfl⟩⟩
  choose w269440 hd using fun i u k => w641515 m a x hx i _ _ (w573381 u k)
  choose k' hk using show ∀ i, ∃ z, Val ⊥ x (w349351 a.d κ (π ∘ a.t) i) z by
    rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
    exacts [w685753 u v, w165790 l _ (w685753 u v), w165790 l _ ⟨_, w641158 _ _ (P.v584202 (w051640 a hx p))⟩]
  obtain ⟨-, Γ, e, Z, E, z⟩ := v467982 (I := I) ε (w := fun o => j.map (v023515 π a.d o)) (w' := Sum.elim (fun _ => v) fun i => of (w269440 i)) (by
    rintro ((_ | _) | l) u i
    exacts [P.v584202 (w573381 u i), w641158 _ _ (P.v584202 (w573381 u i)), P.v584202 (hd l u i)]) hk (fun _ => w321856.1) q
  have E' := (v284890 hc w126443).1 (E.map ψ)
  have w097175 : ∀ f : w140278 T ⊥ x, ψ f ∈ μ.O (o.pr x) := fun f => ((w265582.val _ _ _).1 (w627368 f)).1
  have z' : (Z.map (↑)).map ψ * (j.map ψ).submatrix I.β id = 1 :=
    (Matrix.map_mul (f := ψ)).symm.trans ((congrArg (·.map ψ) z).trans (Matrix.map_one _ ψ.map_zero ψ.map_one))
  let Q : w544874 μ.M N n := ⟨c.t, fun i => (c.δ i).restrictScalars ℤ, 0, 0, fun i => ((Γ i).map (↑)).map ψ, (j.map ψ).submatrix I.z id, 0⟩
  have w636601 := w515110 Q (j := j.map ψ) (fun p => congrArg (j.map ψ) (congrFun wi.2.1 p)) fun i u u' h => E'.1 i u u' (wi.1 ▸ h)
  have w555825 : (of fun i => Q.w324956 (w i) (b i)) = (j.map ψ).submatrix I.β id :=
    funext fun i => (congrArg₂ Q.w324956 (wi.2.2 i).1 (wi.2.2 i).2).symm.trans (w636601 _)
  obtain ⟨X, hX⟩ := w321856.2
  refine ⟨Z.map (↑), z, funext fun u => ?_⟩
  have U := w520274 D K μ n c N _ π' _ Q ((e.map (↑)).map ψ) ((Z.map (↑)).map ψ) w b iso w962180 pl w510753
    (fun i => ⟨rfl, (hc i).1 ▸ w136914 _ _ (w051640 a hx i), fun _ => rfl⟩)
    (fun i p => ⟨⟨((w265582.val _ _ _).1 (P.v584202 (w573381 _ _))).1, w136914 _ _ (w573381 _ _)⟩, fun k => ⟨w097175 _, fun γ h σ s => ?_, w097175 _, w097175 _,
      fun γ h σ s => ?_⟩⟩)
    (by rw [w555825]; exact z')
    (P.w962307 ((congrArg (· * X) (Matrix.ext fun p k => ((w265582.val _ _ _).1 (P.v584202 (w573381 (I.z p) k))).2)).trans hX))
    (flat E' z' fun i f => (P.w303268 (P.pull c (P.w653165 g) pl) c i _).trans
      (Finset.sum_congr rfl fun l _ => congrArg _ (P.w774783 _ _)))
    ((congrArg (submatrix · I.z id) E'.2.1).trans E'.2.2.1) (v489123 u) u.2
  · rw [w636601] at U
    rw [Matrix.map_mul]
    exact U.symm
  · refine congrFun₂ (w526921 σ.toRingHom z' (Matrix.ext fun _ _ => w136914 _ _ (w573381 _ _) γ h σ s) ?_) p k
    rw [show (j.map ψ).submatrix I.β id * Q.Γ i = _ from (E.map ψ).w868153 i]
    exact Matrix.ext fun _ _ => (map_sub σ _ _).trans (congrArg₂ _ (w136914 _ _ (w573381 _ _) γ h σ s) (w136914 _ _ (hd _ _ _) γ h σ s))
  · refine congrFun₂ (w526921 σ.toRingHom z' (Matrix.ext fun _ _ => w136914 _ _ (w573381 _ _) γ h σ s) ?_) p k
    rw [mul_eq_one_comm.1 z']
    exact Matrix.map_one _ (map_zero _) (map_one _)

include H w265582 hc pl w126443 in
theorem small (w520274 : w121271) (h0 : v132643 m R) (w900349 : N ≤ R) (gp : w997872 ξ ε) (iso : D.v463352 D (o.mat g)) (w962180 : w625294 D (o.mat g) (o.pr x))
    (w510753 : c.w799124 (o.pr x)) (hx : a.w231743 x) (w136914 : ∀ f z, Val m.Γ x f z → w639445 (ψ f)) (pb : w497977 g π)
    (w165243 : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) {p : (m.κ → ℂ) → ℂ} (hp : w704041 ℂ R p) (w692714 : ∀ x, T.ev x (m.J a.I) = p (w594299 m x))
    (w986635 : w436018 ℂ R (w594299 m x)) (r1 : w816339 ℂ R (w594299 m ξ) (w594299 m ξ)) (r2 : w816339 ℂ R (w594299 m ξ) (w594299 m (g • ξ)))
    {Q : w544874 (w140278 T m.Γ x) N n} (ok : Q.v364617) (re : w704916.Real c Q (ψ.comp (w140278 T m.Γ x).subtype) (of fun i => c.row (w i) (b i)))
    (hw : ∀ i, (w i).length ≤ 2 ∧ Q.w324956 (w i) (b i) = Pi.single i 1) {Y : w427199 N (w140278 T m.Γ x)}
    (kl : (of fun i => c.row (w i) (b i)) * (w825663 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ *
      Y.map (ψ.comp (w140278 T m.Γ x).subtype) = 1)
    (hj : ∀ u k, ψ (j u k) = v376252 c (v489123 u) u.2 (w k) (b k) ∧ w878349 R m a (fun _ => True) (j u k))
    (w146974 : w816339 ℂ R (w594299 m ξ) fun u v => ε (κ u v)) (w685753 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) (hκ : ∀ u, (π' ∘ c.row (v489123 u) u.2) ᵥ*
      (v083616 (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (v489123 v) v.2) :
    w816339 ℂ ((w601798 H.g h0.1).v836415 28) (w594299 m ξ) (of fun (u : w689164 n) k => ε (Q.w324956 (v489123 u) u.2 k)) := by
  obtain ⟨I, wi⟩ := w422585 (fun i => (hw i).1) b
  have u0 := fun i => (w601798 H.g h0.1).up (Nat.zero_le i)
  have := fun i => H.w296653.w975141 ((w601798 H.g h0.1).w774495 i)
  have := v989661 H h0.1 h0.2.1
  have := v989661 H h0.1 (a.hn.trans_le h0.2.2.2.1)
  have := v989661 H h0.1 w900349
  have w535036 := fun i => v551004 H h0.1 (Fintype.card (w689164 n)) i
  have w856232 : a.w231743 ξ := one_smul T.G ξ ▸ w468010 a gp.1 hx 1
  obtain ⟨r, hr⟩ : ∃ r, r = of fun u : w689164 n => Q.w324956 (v489123 u) u.2 := ⟨_, rfl⟩
  have e1 : r.map (ψ.comp (w140278 T m.Γ x).subtype) * (of fun i => c.row (w i) (b i)) = of fun u => c.row (v489123 u) u.2 :=
    hr ▸ funext fun u => P.w474364 re _ _
  have e2 : j.map ψ = (of fun u : w689164 n => c.row (v489123 u) u.2) * ((w825663 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) :=
    Matrix.ext fun u k => (hj u k).1
  have tr := fun V W => w399586 (j := j) (V := V) (W := W) (κ := κ) hc pl w126443 wi
  have w202979 := fun j v => v570701 (j := j) (v := v) (ε := ε) w265582 hc pl w126443 w520274 wi iso w962180 w510753 hx w136914 w685753
  generalize (of fun i => c.row (w i) (b i)) = 𝓔 at *
  have w694113 : j.map ψ * Y.map (ψ.comp (w140278 T m.Γ x).subtype) = r.map (ψ.comp (w140278 T m.Γ x).subtype) := by
    rw [e2, ← e1, Matrix.mul_assoc _ 𝓔, Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, kl, Matrix.mul_one]
  have w033666 : j * Y.map (↑) = r.map (↑) := Matrix.map_injective ψ.injective ((Matrix.map_mul (f := ψ)).trans w694113)
  replace tr := tr (Y.map (ψ.comp (w140278 T m.Γ x).subtype) * 𝓔) ((w825663 D.L μ.M)⁻¹ * 𝓔ᵀ) (by rw [← Matrix.mul_assoc, w694113, e1])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, mul_eq_one_comm.1 kl]) hκ
  have hC : ∀ v : Matrix (w689164 n) (Fin N) ℂ, (∀ u i, Val ⊥ x (j u i) (v u i)) → w189078 I v := fun v w573381 => by
    have := (w830891 T m.Γ x).charZero
    obtain ⟨X, hX⟩ := v598741 ok
    have e : v * Y.map (w830891 T m.Γ x) = r.map (w830891 T m.Γ x) := Matrix.ext fun u k => w415272
      (v082918 _ fun i => w110081 (w573381 u i) (P.v584202 (w627368 (Y i k))))
      ((congrArg (Val ⊥ x · _) (congrFun₂ w033666 u k)).mpr (P.v584202 (w627368 (r u k))))
    have one := Matrix.map_one (n := Fin N) _ (w830891 T m.Γ x).map_zero (w830891 T m.Γ x).map_one
    have rβ : r.submatrix I.β id = 1 := funext fun k => by
      rw [hr]
      change Q.w324956 (v489123 (I.β k)) (I.β k).2 = _
      rw [(wi.2.2 k).1, (wi.2.2 k).2, (hw k).2]
      exact funext fun l => (Pi.single_apply k 1 l).trans (if_congr eq_comm rfl rfl)
    have w744206 : r.submatrix I.z id = Q.l := by rw [hr, wi.2.1]; rfl
    refine ⟨(isUnit_det_of_right_inverse ((congrArg (submatrix · I.β id) e).trans
      ((congrArg (·.map (w830891 T m.Γ x)) rβ).trans one))).ne_zero, Y.map (w830891 T m.Γ x) * X.map (w830891 T m.Γ x), ?_⟩
    rw [← Matrix.mul_assoc, show v.submatrix I.z id * Y.map (w830891 T m.Γ x) = Q.l.map (w830891 T m.Γ x) from (congrArg (submatrix · I.z id) e).trans
      (congrArg (·.map (w830891 T m.Γ x)) w744206), ← Matrix.map_mul, hX]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have w022064 := v510590 H h0.1 0 (w060367 _ (fun b : Fin n => a.I (b.cast a.hn).succ) (a.I 0)) (w583320 h0.2.1) r2
  rw [← funext fun b => w415272 (gp.2 _) ((w165243 _ _ _).2 (P.v584202 (w051640 a (w468010 a gp.1 hx g) b)))] at w022064
  have w293067 := fun i => H.w293067 T m _ (w249396 h0 (u0 i)) ξ ε gp n a
  obtain ⟨j', ⟨v, w573381, w321856⟩, q, rj⟩ := spec H a (w249396 h0 (u0 6)) gp hx pb w165243 (fun j => (hp j).imp fun _ h => ⟨w060607.w172116 h.1 (u0 _), h.2⟩)
    w692714 (fun j => w060607.w758391 (w986635 j) (u0 _)) (w504751 r1 (u0 _)) (w504751 r2 (u0 _)) (w535036 5).le ((Fintype.card_fin N).trans_le (w900349.trans (u0 _)))
    (v551004 H h0.1 (Fintype.card (w247873 (w689164 n) n)) 5).le (fun u k => (hj u k).2.imp fun _ h => ⟨h.1.trans (u0 _), h.2⟩)
    (k := w349351 a.d κ (π ∘ a.t)) (w230881.2 (by
      rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
      exacts [w504751 (w230881.1 (w230881.1 w146974 u) v) (u0 _), w504751 (w293067 5 l _ w856232 (w504751 (w230881.1 (w230881.1 w146974 u) v) (u0 _)))
        ((w601798 H.g h0.1).v639272 5).ge, w504751 (w293067 5 l _ w856232 (w230881.1 w022064 p)) ((w601798 H.g h0.1).v639272 5).ge]))
    (w399838.K.P.w377051 (w381638 (w975141 ((w601798 H.g h0.1).w774495 (1 + 1))) I) (w020604 H h0.1 2 30))
    (w399838.K.P.w377051 (w149542 (w975141 ((w601798 H.g h0.1).w774495 (1 + 1))) I) (w020604 H h0.1 2 36)) hC
    fun x' w' k' h1 h2 d => (v467982 ψ (w := fun o => j.map (v023515 π a.d o)) h1 h2 d fun _ => tr).1
  obtain ⟨Z, z, w574061⟩ := w202979 j' v w573381 w321856 q
  have w727708 : j' * Z = r.map (↑) := Matrix.map_injective ψ.injective (by
    have := congrArg (· * (w825663 D.L μ.M)⁻¹ * 𝓔ᵀ * Y.map (ψ.comp (w140278 T m.Γ x).subtype)) (w574061.trans e1.symm)
    simp only [Matrix.mul_assoc] at this kl
    rwa [kl, Matrix.mul_one, Matrix.mul_one] at this)
  have := v510590 H h0.1 (22 + 1) (w287450 _ I) (w583320 h0.2.1) (w504751 rj (Function.iterate_add_apply F 17 6 R).ge)
  rw [inv_eq_left_inv (A := (j'.map ε).submatrix I.β id) (B := Z.map ε) ((Matrix.map_mul (f := ε)).symm.trans
    ((congrArg (·.map ε) z).trans (Matrix.map_one _ ε.map_zero ε.map_one))), ← Matrix.map_mul, w727708, hr] at this
  exact this
end w399838.C.J
