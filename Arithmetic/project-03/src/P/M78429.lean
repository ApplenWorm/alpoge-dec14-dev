module
public import P.M35996
public import P.M34581
public import P.M04412

@[expose] public section

namespace w439130.V.w618655
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem w855058.at {i : ℕ} (h : w855058 G^[99 ^ i] P) (hG : w767388 G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.w991492 hij)

theorem w855058.next {i : ℕ} (h : w855058 G^[99 ^ i] P) (hG : w767388 G) (hi : i ≤ 99 := by norm_num) :
    w855058 (w126701 G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.w111181 hi b).trans (h' b)

theorem w767388.w858901 (hG : w767388 G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : w855058 G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.w059522 i h')

theorem w767388.w049585 (hG : w767388 G) (h : ∀ G', v383889 1 G^[99 ^ 0] G' → P G') : w855058 (w618655.w126701 G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

open v074912 in
theorem w634007 : w880038 := by
  intro w496484 w129731 count dependent relative root base cramer above quot span simple deriv norm relation w740714 etale
    normal minpoly integral w151690 G G' hG
  have h₀ := hG.1
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  have am := h₀.w858901 0 fun _ h => w496484 _ _ h
  have co := h₀.w858901 0 fun _ h => count _ _ h
  have de := h₀.w858901 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have w628036 := h₀.w858901 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have w425014 := h₁.w049585 fun _ h => w129731 _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.w049585 fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((w628036.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace w628036 := (w628036.next h₀).next h₁
  have w723876 := h₂.w858901 0 fun _ h => root _ _ h
  have w925231 := h₂.w858901 1 fun _ h => base _ _ h (w723876.at h₂ 1)
  have cr := h₂.w858901 0 fun _ h => cramer _ _ h (am.at h₂ 0) (w425014.at h₂ 0)
  have w085426 := h₂.w858901 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have w705934 := h₂.w858901 2 fun _ h => quot _ _ h (w425014.at h₂ 2) (de.at h₂ 2) (w925231.at h₂ 2) (w085426.at h₂ 2)
  have sp := h₂.w858901 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (w425014.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (w085426.at h₂ 3) (w705934.at h₂ 3)
  have w233073 := h₂.w858901 0 fun _ h => simple _ _ h
  have w269440 := h₂.w858901 1 fun _ h => deriv _ _ h (am.at h₂ 1) (w425014.at h₂ 1) (w233073.at h₂ 1)
  have nm := h₂.w858901 0 fun _ h => norm _ _ h (w425014.at h₂ 0)
  have re := h₂.w858901 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have w368920 := h₂.w858901 1 fun _ h => etale _ _ h w740714 (re.at h₂ 1)
  have it := h₂.w858901 4 fun _ h => integral _ _ h minpoly (w425014.at h₂ 4) (w628036.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.w858901 0 fun _ h => w151690 _ _ h (w425014.at h₂ 0) (w628036.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (w425014.next h₂) _ hG.2, (de.next h₂) _ hG.2, (w628036.next h₂) _ hG.2, (w705934.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (w233073.next h₂) _ hG.2, (w269440.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (w368920.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩

open v477383 in
theorem w803010 (w564485 : w966260.v542217.v483322) (lattice : w966260.Core.w198181)
    (w392772 : v801307.w041269) (denominator : v801307.w452771) (w630204 : v748001.w895891)
    (fixed : v621234.v519249) (w364708 : v621234.w567295) (clear : v621234.w309416) (w424242 : v756704.w664717)
    (w572856 : ∀ (p : ℕ) [Fact p.Prime], w966260.w738162.w865998 p (w357961.w080701.w702044 p)) (choice : v756704.w915604)
    (height : w003633) (wide : w791717) (w691511 : w414464) (algebra : w487287)
    (w156835 : w298177) (w171289 : w559380) (w652370 : w542569)
    (w378697 : w652234) (w729032 : w093826) (merge : w546717) (w215121 : w967222)
    (input : w344063) (w119037 : w467986) (w515110 : w395872) (trace : w591479)
    (weights : w004645) (base : w001826) (w833226 : w122168) (lifts : w080762)
    (cover : w633369) (w518335 : w917330) (taylor : w744619)
    (w030589 : w513652) (family : w505106) (w960936 : w206877)
    (classes : w324776) (count : w283774) (w382262 : w807164) (formula : w326947)
    (gate : w892975) : w015205 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  have wi := h₀.w858901 0 fun _ h => wide _ _ h hc
  have w398810 := h₀.w858901 0 fun _ h => w691511 _ _ h
  have al := h₀.w858901 1 fun _ h => algebra w564485 _ _ h (w398810.at h₀ 1)
  have sp := h₀.w858901 0 fun _ h => w156835 _ _ h
  have sh := h₀.w858901 0 fun _ h => (w171289 lattice _ _ h).2
  have st := h₁.w049585 fun _ h => w652370 w392772 _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.w049585 fun _ h => w515110 _ _ h
  have ws := h₁.w049585 fun _ h => weights _ _ h
  have el := h₁.w049585 fun _ h => w030589 clear _ _ h
  have he := h₂.w858901 0 fun _ h => height _ _ h
  have re := h₂.w858901 0 fun _ h => (w171289 lattice _ _ h).1
  have w492569 := h₂.w858901 0 fun _ h => w378697 w564485 _ _ h
  have w845128 := h₂.w858901 1 fun _ h => w729032 _ _ h (w492569.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have w470490 := h₂.w858901 1 fun _ h => merge w392772 denominator _ _ h (re.at h₂ 1)
  have w419095 := h₂.w858901 0 fun _ h => w215121 _ _ h
  have w530770 := h₂.w858901 0 fun _ h => input w564485 _ _ h (sp.at h₂ 0)
  have w425014 := h₂.w858901 2 fun _ h => w119037 denominator _ _ h (w845128.at h₂ 2) (w470490.at h₂ 2) (w419095.at h₂ 2) (w530770.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.w858901 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have w925231 := h₂.w858901 0 fun _ h => base _ _ h
  have fd := h₂.w858901 1 fun _ h => w833226 w630204 _ _ h (tr.at h₂ 1)
  have pf := h₂.w858901 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (w925231.at h₂ 3) (fd.at h₂ 3) (w425014.at h₂ 3)
  have w309973 := h₂.w858901 0 fun _ h => w518335 fixed w364708 _ _ h
  have ta := h₂.w858901 1 fun _ h => taylor clear _ _ h (w309973.at h₂ 1)
  have fa := h₂.w858901 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.w858901 0 fun _ h => w960936 _ _ h
  have cc := h₂.w858901 0 fun _ h => classes _ _ h
  have cn := h₂.w858901 0 fun _ h => count _ _ h
  have w590779 := h₂.w858901 1 fun _ h => w382262 w424242 w572856 _ _ h (un.at h₂ 1)
  have cf := h₂.w858901 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.w858901 5 fun _ h => gate choice _ _ h (w590779.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Field in
theorem w350765 (dual : w866641) (w543663 : w850248.w248227) (ext : w850248.w469660)
    (w314268 : w850248.w044463) (minor : w850248.w608567) (w046266 : w972680.w573061)
    (free : w972680.w556898) (covers : w972680.w123252)
    (identities : w972680.w427214) (compare : v665907.w639977) (height : w003633)
    (tangent : w448835) (lift : w728494) (etale : w955944) (w381944 : w966245)
    (basis : w826350) (point : w975875) (w129731 : w907043) (deriv : w387619)
    (generator : w050876) (exchange : w701165) (tree : w355578)
    (model : w128635) (gate : w090488) (choice : w095271) (root : w734786)
    (contraction : w003817) (relation : w572251) (step : w247632) : w971860 := by
  intro G G' hG (la : w855058 G^[99 ^ 0] _) (w894435 : w855058 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.w858901 0 fun _ h => height _ _ h
  have ta := h₀.w858901 0 fun _ h => tangent _ _ h
  have w379032 := h₀.w858901 0 fun _ h => w381944 dual lift etale _ _ h (la.at h₀ 0)
  have w613781 := h₀.w858901 0 fun _ h => point _ _ h (la.at h₀ 0)
  have w156232 := h₀.w858901 1 fun _ h => w129731 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.w858901 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.w858901 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.w858901 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have w097175 := h₀.w858901 1 fun _ h =>
    model free covers identities (tree w046266) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.w858901 2 fun _ h => gate _ _ h (la.at h₀ 2) (w097175.at h₀ 2) (w894435.at h₀ 2)
  have w723876 := h₀.w858901 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.w858901 1 fun _ h =>
    contraction (choice w543663 ext) w314268 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (w723876.at h₀ 1)
  have sr := h₀.w858901 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (w156232.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.w858901 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (w379032.at h₀ 4) (w613781.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

open w798481 in
theorem w118543 (dual : w866641) (ext : w850248.w469660) (le : v665907.w472291)
    (euler : v878938.w449102) (sum : w874488.w739761) (count : w874488.w919304)
    (height : w003633) (tangent : w448835) (point : Field.w975875)
    (w129731 : Field.w907043) (frames : w315431) (quot : w703689)
    (w683356 : w093818) (w650267 : w775391) (normal : w065694) (w990904 : w184697)
    (w290733 : w787850) (w982453 : w039142) (integers : w872573) (zero : w681193)
    (w382262 : w856223) (w927919 : w803928) (field : w724341)
    (w483221 : w805485) (w135156 : w057562) (w342749 : w851057) : w329741 := by
  intro G G' hG (la : w855058 G^[99 ^ 0] _) (w733006 : w855058 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.w858901 0 fun _ h => height _ _ h
  have ta := h₀.w858901 0 fun _ h => tangent _ _ h
  have w613781 := h₀.w858901 0 fun _ h => point _ _ h (la.at h₀ 0)
  have w156232 := h₀.w858901 1 fun _ h => w129731 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.w858901 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (w733006.at h₀ 1)
  have w814766 := h₀.w858901 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.w858901 0 fun _ h => w683356 _ _ h
  have ho := h₀.w858901 0 fun _ h => w650267 _ _ h
  have nb := h₀.w858901 3 fun _ h => normal euler _ _ h (w814766.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.w858901 4 fun _ h => w290733 w990904 _ _ h (nb.at h₀ 4)
  have w654577 := h₀.w858901 3 fun _ h => w982453 _ _ h (w814766.at h₀ 3)
  have it := h₀.w858901 4 fun _ h => integers _ _ h (w654577.at h₀ 4)
  have nz := h₀.w858901 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have w941228 := h₀.w858901 1 fun _ h => w382262 _ _ h (nz.at h₀ 1)
  have hy := h₀.w858901 5 fun _ h => w927919 _ _ h (w941228.at h₀ 5) (ga.at h₀ 5)
  have w511031 := h₀.w858901 2 fun _ h => field _ _ h (la.at h₀ 2) (w156232.at h₀ 2) (fr.at h₀ 2)
  have w910061 := h₀.w858901 0 fun _ h => w483221 _ _ h (la.at h₀ 0)
  have w985925 := h₀.w858901 3 fun _ h => w135156 sum count _ _ h (la.at h₀ 3) (w613781.at h₀ 3) (w910061.at h₀ 3) (w511031.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (w654577.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    w342749 dual ext _ ((w985925.next h₀) _ hG.2)⟩

end w439130.V.w618655
