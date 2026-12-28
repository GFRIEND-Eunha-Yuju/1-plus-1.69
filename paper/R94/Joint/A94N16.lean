import Overlap93

/-! R94. Integrate the off-diagonal pair cells against a finer logarithmic
partition. Each subinterval carries two positive endpoint weights. Verify
the lower log ratio and the upper first moment before applying the R81
chord inequality, then charge the same progression error once per band. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 90000000
open scoped Classical
namespace Article169.A94N16
open Real Finset Sift Charge55
open A90N18 (Y Y_lt joint_product)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
variable {N i j k : ℕ} {x : ℝ}

open private Article169.R66A14.edge Article169.R66A14.ap Article169.R66A14.x0
  Article169.R66A14.X from R66A14
open private Article169.R66A03.block from R66A03
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11
open private Article169.A81N17.cell Article169.A81N17.cum Article169.A81N17.diff
  Article169.A81N17.upper Article169.A81N17.vert Article169.A81N17.coeff
  Article169.A81N17.ker Article169.A81N17.pair Article169.A81N17.pairMass from A81N17
open private Article169.BQ16.keys Article169.BQ16.inject from Route60.Q16
open private Article169.A80N17.cellErr from A80N17
local notation "ed" => Article169.R66A14.edge
local notation "bl" => Article169.R66A03.block
local notation "sz" => V04.size
local notation "ker" => Article169.A81N17.ker
local notation "coef" => Article169.A81N17.coeff
local notation "cost" => Article169.A80N17.cellErr
local notation "keys" => Article169.BQ16.keys

/-- The first axis has 52 pieces. Each second axis has its own mesh. -/
private def steps (i : ℕ) := (([52, 38, 38, 22, 23, 38, 43, 30, 10, 10, 52] : List ℕ).getD i 0)
private def pt (i k : ℕ) : ℚ := ed i + (ed (i+1) - ed i) * k / steps i
private def weights (i k : ℕ) : ℕ × ℕ :=
  (([[ (1982470885231, 1979861005019),
      (1974641511058, 1972052248254),
      (1966873734282, 1964304846980),
      (1959166831529, 1956618080197),
      (1951520089623, 1948991239238),
      (1943932806838, 1941423626085),
      (1936404292336, 1933914553502),
      (1928933866149, 1926463344636),
      (1921520858483, 1919069333303),
      (1914164609708, 1911731863600),
      (1906864470584, 1904450289291),
      (1899619801746, 1897223973940),
      (1892429973281, 1890052290961),
      (1885294364458, 1882934623524),
      (1878212364744, 1875870363188),
      (1871183372178, 1868858911174),
      (1864206793664, 1861899677734),
      (1857282045115, 1854992081676),
      (1850408551249, 1848135550243),
      (1843585745059, 1841329519324),
      (1836813067822, 1834573433135),
      (1830089969178, 1827866743837),
      (1823415906746, 1821208911622),
      (1816790345901, 1814599404645),
      (1810212760012, 1808037698503),
      (1803682629814, 1801523276583),
      (1797199443335, 1795055629863),
      (1790762696709, 1788634255836),
      (1784371892003, 1782258660415),
      (1778026539928, 1775928354977),
      (1771726156539, 1769642859402),
      (1765470266054, 1763401699020),
      (1759258398544, 1757204406674),
      (1753090091018, 1751050521405),
      (1746964887119, 1744939588526),
      (1740882336018, 1738871160500),
      (1734841994274, 1732844794867),
      (1728843423803, 1726860056053),
      (1722886193180, 1720916513862),
      (1716969875936, 1715013744967),
      (1711094052287, 1709151330985),
      (1705258307913, 1703328859496),
      (1699462234476, 1697545923333),
      (1693705428397, 1691802121611),
      (1687987492026, 1686097058375),
      (1682308032833, 1680430343224),
      (1676666664473, 1674801590071),
      (1671063004104, 1669210419641),
      (1665496675822, 1663656455876),
      (1659967307097, 1658139329319),
      (1654474531096, 1652658674634),
      (1649017986245, 1647214130881) ],
    [ (1814842328126, 1812655549701),
      (1808278816650, 1806107866814),
      (1801762608470, 1799607317357),
      (1795293194805, 1793153393467),
      (1788870072883, 1786745595808),
      (1782492747768, 1780383431492),
      (1776160731260, 1774066414922),
      (1769873542653, 1767794066789),
      (1763630707170, 1761565915389),
      (1757431757191, 1755381495162),
      (1751276231501, 1749240347209),
      (1745163675724, 1743142018632),
      (1739093641396, 1737086063235),
      (1733065685994, 1731072041277),
      (1727079373979, 1725099518219),
      (1721134274835, 1719168066469),
      (1715229964773, 1713277263479),
      (1709366025492, 1707426692779),
      (1703542044050, 1701615943909),
      (1697757613631, 1695844611462),
      (1692012332277, 1690112296159),
      (1686305804623, 1684418602935),
      (1680637639282, 1678763143364),
      (1675007451069, 1673145533265),
      (1669414859505, 1667565394019),
      (1663859488958, 1662022352258),
      (1658340969576, 1656516038768),
      (1652858935420, 1651046090186),
      (1647413026135, 1645612147174),
      (1642002885863, 1640213855345),
      (1636628163026, 1634850865325),
      (1631288511330, 1629522831601),
      (1625983588340, 1624229413793),
      (1620713056534, 1618970275458),
      (1615476582586, 1613745084662),
      (1610273837316, 1608553513890),
      (1605104496070, 1603395239530),
      (1599968237952, 1598269942504) ],
    [ (1649799880193, 1647993586928),
      (1644374077917, 1642579684754),
      (1638983847009, 1637201237096),
      (1633628838535, 1631857897083),
      (1628308708711, 1626549321755),
      (1623023117901, 1621275172915),
      (1617771730567, 1616035117035),
      (1612554215917, 1610828824469),
      (1607370247399, 1605655969819),
      (1602219501982, 1600516232516),
      (1597101662067, 1595409294782),
      (1592016412850, 1590334844128),
      (1586963444224, 1585292571330),
      (1581942449729, 1580282171350),
      (1576953126958, 1575303342808),
      (1571995176582, 1570355788833),
      (1567068304481, 1565439214820),
      (1562172218703, 1560553331345),
      (1557306632107, 1555697851416),
      (1552471260174, 1550872492543),
      (1547665822306, 1546076975333),
      (1542890041852, 1541311023356),
      (1538143644821, 1536574364322),
      (1533426360558, 1531866729303),
      (1528737922463, 1527187851914),
      (1524078066787, 1522537469413),
      (1519446532795, 1517915322440),
      (1514843062988, 1513321154699),
      (1510267403095, 1508754712871),
      (1505719301818, 1504215746775),
      (1501198511351, 1499704008759),
      (1496704785686, 1495219255299),
      (1492237883384, 1490761244148),
      (1487797564142, 1486329737672),
      (1483383591869, 1481924499698),
      (1478995732907, 1477545297204),
      (1474633755750, 1473191900517),
      (1470297432313, 1468864081967) ],
    [ (1392754873945, 1391469660459),
      (1388886095954, 1387608050338),
      (1385038751408, 1383767814725),
      (1381212662928, 1379948776400),
      (1377407654494, 1376150760688),
      (1373623553096, 1372373593759),
      (1369860186437, 1368617104866),
      (1366117384673, 1364881124558),
      (1362394979680, 1361165485360),
      (1358692805094, 1357470021683),
      (1355010696431, 1353794569655),
      (1351348491280, 1350138966880),
      (1347706028461, 1346503053230),
      (1344083148756, 1342886670069),
      (1340479694611, 1339289660504),
      (1336895510314, 1335711869162),
      (1333330441524, 1332153142615),
      (1329784336030, 1328613328579),
      (1326257043126, 1325092276494),
      (1322748412720, 1321589838370),
      (1319258297578, 1318105866507),
      (1315786551562, 1314640215211) ],
    [ (1369339238228, 1368096884832),
      (1365599279237, 1364363739775),
      (1361879693982, 1360650912542),
      (1358180316173, 1356958237972),
      (1354500981688, 1353285552327),
      (1350841527986, 1349632693829),
      (1347201794341, 1345999502379),
      (1343581622158, 1342385819195),
      (1339980853527, 1338791488208),
      (1336399333218, 1335216354027),
      (1332836907435, 1331660263137),
      (1329293423783, 1328123063888),
      (1325768731733, 1324604605988),
      (1322262681695, 1321104741385),
      (1318775126480, 1317623322767),
      (1315305920251, 1314160204567),
      (1311854918350, 1310715243095),
      (1308421978036, 1307288295762),
      (1305006957838, 1303879221686),
      (1301609717815, 1300487881394),
      (1298230119206, 1297114137133),
      (1294868025394, 1293757851871),
      (1291523300714, 1290418890449) ],
    [ (1299486050939, 1298367850084),
      (1296117457185, 1295005082254),
      (1292766282962, 1291659688344),
      (1289432393255, 1288331534300),
      (1286115654723, 1285020487162),
      (1282815935095, 1281726415631),
      (1279533103909, 1278449189297),
      (1276267031871, 1275188679244),
      (1273017591181, 1271944757691),
      (1269784654485, 1268717299004),
      (1266568097157, 1265506177387),
      (1263367794668, 1262311269474),
      (1260183623700, 1259132453186),
      (1257015463079, 1255969606769),
      (1253863192538, 1252822609997),
      (1250726692479, 1249691344379),
      (1247605844757, 1246575692347),
      (1244500532881, 1243475537026),
      (1241410640849, 1240390763367),
      (1238336054200, 1237321257069),
      (1235276659300, 1234266905263),
      (1232232344068, 1231227595760),
      (1229202997326, 1228203217672),
      (1226188508384, 1225193661799),
      (1223188768911, 1222198818736),
      (1220203670981, 1219218580796),
      (1217233106993, 1216252842064),
      (1214276971492, 1213301496555),
      (1211335159149, 1210364440204),
      (1208407566702, 1207441568905),
      (1205494091449, 1204532779990),
      (1202594630835, 1201637972617),
      (1199709084380, 1198757045823),
      (1196837351733, 1195889900442),
      (1193979334757, 1193036437002),
      (1191134934872, 1190196558353),
      (1188304054863, 1187370167841),
      (1185486598898, 1184557169268) ],
    [ (1184514651343, 1183586749342),
      (1181715114739, 1180791627802),
      (1178928780247, 1178009676705),
      (1176155553955, 1175240803924),
      (1173395344234, 1172484916798),
      (1170648059786, 1169741924059),
      (1167913609689, 1167011735767),
      (1165191903751, 1164294262937),
      (1162482854043, 1161589415990),
      (1159786372018, 1158897107608),
      (1157102370234, 1156217250996),
      (1154430762685, 1153549759533),
      (1151771463288, 1150894548263),
      (1149124387719, 1148251532045),
      (1146489451240, 1145620627703),
      (1143866571199, 1143001751514),
      (1141255664197, 1140394822017),
      (1138656649259, 1137799756832),
      (1136069444788, 1135216475682),
      (1133493971104, 1132644897843),
      (1130930147615, 1130084944950),
      (1128377896499, 1127536537307),
      (1125837138778, 1124999597788),
      (1123307797382, 1122474048764),
      (1120789795677, 1119959813556),
      (1118283057238, 1117456816646),
      (1115787506411, 1114964983101),
      (1113303069249, 1112484237624),
      (1110829671210, 1110014506836),
      (1108367238802, 1107555717620),
      (1105915699351, 1105107797338),
      (1103474981136, 1102670673682),
      (1101045012071, 1100244275975),
      (1098625721473, 1097828533393),
      (1096217039043, 1095423375968),
      (1093818895563, 1093028733879),
      (1091431221701, 1090644538631),
      (1089053949012, 1088270722043),
      (1086687009954, 1085907216219),
      (1084330336898, 1083553954523),
      (1081983863370, 1081210870327),
      (1079647523368, 1078877897680),
      (1077321251534, 1076554971124) ],
    [ (1048016796965, 1047292176135),
      (1045824696177, 1045103135468),
      (1043641746042, 1042923227233),
      (1041467890028, 1040752393755),
      (1039303070999, 1038590578910),
      (1037147233052, 1036437726282),
      (1035000320420, 1034293780248),
      (1032862277751, 1032158685690),
      (1030733049852, 1030032388241),
      (1028612582829, 1027914833138),
      (1026500822268, 1025805967028),
      (1024397714745, 1023705736452),
      (1022303207351, 1021614088310),
      (1020217247648, 1019530969896),
      (1018139783071, 1017456329486),
      (1016070761760, 1015390115499),
      (1014010132843, 1013332276206),
      (1011957844707, 1011282761447),
      (1009913847642, 1009241519984),
      (1007878090521, 1007208502806),
      (1005850523854, 1005183660073),
      (1003831099334, 1003166941561),
      (1001819766842, 1001158299643),
      (999816477868, 999157685867),
      (997821184913, 997165051545),
      (995833839840, 995180349391),
      (993854395672, 993203531719),
      (991882804844, 991234552180),
      (989919020419, 989273364541),
      (987962997271, 987319921497) ],
    [ (751618544254, 751251578492),
      (750490363149, 750124529879),
      (749365563402, 749000858231),
      (748244130431, 747880547797),
      (747126048234, 746763584425),
      (746011302967, 745649951988),
      (744899879154, 744539636167),
      (743791762588, 743432621553),
      (742686937182, 742328894790),
      (741585389205, 741228440344) ],
    [ (819220290464, 818781711774),
      (817880225806, 817443112924),
      (816544538551, 816108883334),
      (815213206680, 814779002251),
      (813886208671, 813453448704),
      (812563523662, 812132201339),
      (811245131602, 810815238266),
      (809931009682, 809502540620),
      (808621139241, 808194085664),
      (807315498466, 806889854075) ],
    [ (870363131202, 869866396405),
      (868850683959, 868355705026),
      (867343483748, 866850252036),
      (865841503804, 865350009744),
      (864344716715, 863854951481),
      (862853095716, 862365050305),
      (861366613653, 860880280032),
      (859885244829, 859400613390),
      (858408962184, 857926024831),
      (856937740267, 856456487561),
      (855471552370, 854991976398),
      (854010373478, 853532464824),
      (852554177352, 852077927894),
      (851102938279, 850628340486),
      (849656632226, 849183676146),
      (848215232676, 847743911242),
      (846778715868, 846309019730),
      (845347056004, 844878977936),
      (843920229285, 843453760524),
      (842498210840, 842033343559),
      (841080976378, 840617702855),
      (839668502634, 839206813527),
      (838260764232, 837800653120),
      (836857738266, 836399197033),
      (835459401131, 835002421680),
      (834065729501, 833610303511),
      (832676699499, 832222819838),
      (831292288253, 830839947279),
      (829912473037, 829461662613),
      (828537230393, 828087943654),
      (827166538245, 826718767138),
      (825800373790, 825354110826),
      (824438714980, 823993952022),
      (823081538369, 822638269720),
      (821728823617, 821287040105),
      (820380547042, 819940242988),
      (819036687930, 818597855504),
      (817697224487, 817259856151),
      (816362134637, 815926223991),
      (815031398052, 814596936621),
      (813704992026, 813271974290),
      (812382896541, 811951314839),
      (811065090120, 810634937839),
      (809751552410, 809322822010),
      (808442262456, 808014946942),
      (807137199418, 806711292377),
      (805836342668, 805411838110),
      (804539673109, 804116562670),
      (803247168898, 802825447588),
      (801958811714, 801538471137),
      (800674579956, 800255615121),
      (799394455001, 798976858625) ]] : List (List (ℕ × ℕ))).getD i []).getD k (0,0)

private def wl (i k : ℕ) : ℚ := (weights i k).1 / (10^15:ℚ)
private def wr (i k : ℕ) : ℚ := (weights i k).2 / (10^15:ℚ)
private def wt (i k : ℕ) := wl i k + if k = 0 then 0 else wr i (k-1)
private def quad (i : ℕ) (f : ℚ → ℚ) := ∑ k ∈ range (steps i + 1), wt i k * f (pt i k)
private def mass (j : ℕ) := quad 0 (fun a ↦ quad j (coef a))

private theorem geometry : ∀ i ∈ range 11, pt i 0 = ed i ∧ pt i (steps i) = ed (i+1) ∧
    wl i (steps i) = 0 ∧ (∀ k ∈ range (steps i + 1), 0.08 ≤ pt i k ∧
      pt i k ≤ ed (i+1) ∧ pt i k ≤ 1 ∧ 0 ≤ wt i k) ∧
    ∀ k ∈ range (steps i), pt i k < pt i (k+1) ∧
      wl i k + wr i k + 2/10^12 ≤ Article169.BQ11.poly (pt i (k+1) / pt i k + 1) ∧
      (pt i (k+1) - pt i k) + 1/10^12 ≤ pt i k * wl i k + pt i (k+1) * wr i k := by
  decide +kernel

private theorem num1 : 0.02206138525270759149 ≤ mass 1 := by decide +kernel
private theorem num2 : 0.01938161160047477895 ≤ mass 2 := by decide +kernel
private theorem num3 : 0.00936067171892942620 ≤ mass 3 := by decide +kernel
private theorem num4 : 0.00924906210767368993 ≤ mass 4 := by decide +kernel
private theorem num5 : 0.01331055124269659656 ≤ mass 5 := by decide +kernel
private theorem num6 : 0.01201762427830092766 ≤ mass 6 := by decide +kernel
private theorem num7 : 0.00629849934931782619 ≤ mass 7 := by decide +kernel
private theorem num8 : 0.00134986854604876861 ≤ mass 8 := by decide +kernel
private theorem num9 : 0.00137148652025858716 ≤ mass 9 := by decide +kernel
private theorem num10 : 0.00516686261652234574 ≤ mass 10 := by decide +kernel

private theorem node (hi : i < 11) (hk : k ∈ range (steps i + 1)) :
    0.08 ≤ (pt i k:ℝ) ∧ (pt i k:ℝ) ≤ ed (i+1) ∧ (pt i k:ℝ) ≤ 1 ∧ 0 ≤ (wt i k:ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := (geometry i (mem_range.mpr hi)).2.2.2.1 k hk
  exact ⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr h1,Rat.cast_le.mpr h2,by exact_mod_cast h3,Rat.cast_nonneg.mpr h4⟩

private theorem oneCell (hn : threshold ≤ N) (hi : i < 11) (hx : x + (ed (i+1):ℝ) ≤ 0.325)
    (hk : k ∈ range (steps i)) :
    (wl i k:ℝ)*ker x (pt i k) + (wr i k:ℝ)*ker x (pt i (k+1)) ≤
      Article169.A81N17.cum N x (pt i (k+1)) - Article169.A81N17.cum N x (pt i k) := by
  have ha := (node hi (k := k) (mem_range.mpr ((mem_range.mp hk).trans (Nat.lt_succ_self _)))).1
  have hb := node hi (k := k+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hk)))
  obtain ⟨hab,hL,hU⟩ := (geometry i (mem_range.mpr hi)).2.2.2.2 k hk
  have hab' : (pt i k:ℝ) < pt i (k+1) := Rat.cast_lt.mpr hab
  rw [← Article169.A81N17.diff hn hab'.le]
  refine Article169.A81N17.cell hn ha hab' hb.2.2.1 (by linarith only [hx,hb.2.1]) ?_ ?_
  · have h1 : 2 ≤ ((pt i (k+1) / pt i k + 1 : ℚ) : ℝ) := by
      push_cast
      have h : 1 ≤ (pt i (k+1):ℝ) / pt i k :=
        (one_le_div (by linarith only [ha] : 0 < (pt i k:ℝ))).mpr hab'.le
      linarith only [h]
    have h := (Rat.cast_le (K:=ℝ)).mpr hL |>.trans (Article169.BQ11.poly_le h1)
    push_cast at h
    rw [add_sub_cancel_right] at h
    exact le_sub_iff_add_le.mpr h
  · have h := (Rat.cast_le (K:=ℝ)).mpr hU
    push_cast at h
    exact h

private def dot (i : ℕ) (f : ℝ → ℝ) := ∑ k ∈ range (steps i + 1), (wt i k:ℝ) * f (pt i k)
private theorem axis (hn : threshold ≤ N) (hi : i < 11) (hx : x + (ed (i+1):ℝ) ≤ 0.325) :
    dot i (ker x) ≤ ∑ p ∈ J12a.band N i, ker x (sz N p) * Z13.a p := by
  have h := sum_le_sum (s := range (steps i)) fun k hk ↦ oneCell hn hi hx hk
  obtain ⟨h0,h1,h2,_⟩ := geometry i (mem_range.mpr hi)
  rw [sum_range_sub (fun k ↦ Article169.A81N17.cum N x (pt i k)),h0,h1,sum_add_distrib] at h
  rw [BD11.band_eq hn (show i < 16 by omega)]
  change _ ≤ ∑ p ∈ bl N (Range52.edge i) (Range52.edge (i+1)), _
  rw [Article169.A81N17.diff hn (BL09.endpoints (show i < 16 by omega)).2]
  refine le_trans (le_of_eq ?_) h
  unfold dot wt
  simp only [Rat.cast_add,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ,h2,Rat.cast_zero,zero_mul,add_zero]
  · rw [sum_range_succ']
    simp


private theorem rectangle (hn : threshold ≤ N) (hi : i < 11) (hj : j < 11)
    (hu : ed (i+1) + ed (j+1) ≤ 0.325) :
    (quad i (fun a ↦ quad j (coef a)):ℝ) ≤ Article169.A81N17.pairMass N i j := by
  have hh : (ed (i+1):ℝ) + ed (j+1) ≤ 0.325 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hu
    norm_num at h ⊢
    exact h
  have ha : (quad i (fun a ↦ quad j (coef a)):ℝ) ≤
      dot i (fun a ↦ ∑ q ∈ J12a.band N j, ker a (sz N q)*Z13.a q) := by
    unfold quad dot
    push_cast
    refine sum_le_sum fun k hk ↦ ?_
    obtain ⟨h1,h2,_,h3⟩ := node hi hk
    apply mul_le_mul_of_nonneg_left _ h3
    refine le_trans ?_ (axis hn hj (add_le_add_left h2 _ |>.trans hh))
    refine sum_le_sum fun l hl ↦ ?_
    obtain ⟨h4,h5,_,h6⟩ := node hj hl
    exact mul_le_mul_of_nonneg_left (Article169.A81N17.vert h1 h4 ((add_le_add h2 h5).trans hh)) h6
  refine ha.trans ?_
  unfold dot Article169.A81N17.pairMass
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := J12a.band N i)]
  refine sum_le_sum fun q hq ↦ ?_
  have hq' := Article169.A81N17.upper hj hq
  have ax := mul_le_mul_of_nonneg_right
    (axis hn hi (x := sz N q) (by linarith only [hh,hq'])) (Article169.R66A14.ap hq)
  unfold dot at ax
  rw [sum_mul,sum_mul] at ax
  refine le_trans (le_of_eq ?_) (ax.trans_eq ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    unfold Article169.A81N17.ker
    rw [add_comm (pt i k:ℝ)]; ring
  · refine sum_congr rfl fun p _ ↦ ?_
    unfold Article169.A81N17.ker
    rw [add_comm (sz N q)]; ring

/-- Transfer one complete rectangle. Refinement does not duplicate the cell error. -/
private theorem mixed (hn : threshold ≤ N) (he : Even N)
    (hj : j < 11) (hne : 0 ≠ j) (hu : ed 1 + ed (j+1) ≤ 0.325)
    {c : ℚ} (hc : c ≤ mass j) :
    (c : ℝ) * BE11.base N - cost N 0 j ≤ BQ16.cross N 0 j := by
  apply A92N06.charge (by omega) hne hn he
  rw [Article169.BQ16.keys, sum_image (Article169.BQ16.inject hne N),sum_product]
  have h := (Rat.cast_le (K:=ℝ)).mpr hc
  unfold mass at h
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left
    (h.trans (rectangle hn (by decide : 0 < 11) hj hu)) (Article169.R66A14.x0 he)).trans ?_
  unfold Article169.A81N17.pairMass
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q hq ↦
    Article169.A81N17.pair hn he (by decide : 0 < 11) hj hu hne hp hq


theorem mix01 (hn : threshold ≤ N) (he : Even N) :
    0.02206138525270759149 * BE11.base N - cost N 0 1 ≤ BQ16.cross N 0 1 := by
  rw [show (0.02206138525270759149:ℝ) = ((0.02206138525270759149:ℚ):ℝ) by norm_num]
  exact mixed (j := 1) hn he (by decide) (by decide) (by decide +kernel) num1

theorem mix02 (hn : threshold ≤ N) (he : Even N) :
    0.01938161160047477895 * BE11.base N - cost N 0 2 ≤ BQ16.cross N 0 2 := by
  rw [show (0.01938161160047477895:ℝ) = ((0.01938161160047477895:ℚ):ℝ) by norm_num]
  exact mixed (j := 2) hn he (by decide) (by decide) (by decide +kernel) num2

theorem mix03 (hn : threshold ≤ N) (he : Even N) :
    0.00936067171892942620 * BE11.base N - cost N 0 3 ≤ BQ16.cross N 0 3 := by
  rw [show (0.00936067171892942620:ℝ) = ((0.00936067171892942620:ℚ):ℝ) by norm_num]
  exact mixed (j := 3) hn he (by decide) (by decide) (by decide +kernel) num3

theorem mix04 (hn : threshold ≤ N) (he : Even N) :
    0.00924906210767368993 * BE11.base N - cost N 0 4 ≤ BQ16.cross N 0 4 := by
  rw [show (0.00924906210767368993:ℝ) = ((0.00924906210767368993:ℚ):ℝ) by norm_num]
  exact mixed (j := 4) hn he (by decide) (by decide) (by decide +kernel) num4

theorem mix05 (hn : threshold ≤ N) (he : Even N) :
    0.01331055124269659656 * BE11.base N - cost N 0 5 ≤ BQ16.cross N 0 5 := by
  rw [show (0.01331055124269659656:ℝ) = ((0.01331055124269659656:ℚ):ℝ) by norm_num]
  exact mixed (j := 5) hn he (by decide) (by decide) (by decide +kernel) num5

theorem mix06 (hn : threshold ≤ N) (he : Even N) :
    0.01201762427830092766 * BE11.base N - cost N 0 6 ≤ BQ16.cross N 0 6 := by
  rw [show (0.01201762427830092766:ℝ) = ((0.01201762427830092766:ℚ):ℝ) by norm_num]
  exact mixed (j := 6) hn he (by decide) (by decide) (by decide +kernel) num6

theorem mix07 (hn : threshold ≤ N) (he : Even N) :
    0.00629849934931782619 * BE11.base N - cost N 0 7 ≤ BQ16.cross N 0 7 := by
  rw [show (0.00629849934931782619:ℝ) = ((0.00629849934931782619:ℚ):ℝ) by norm_num]
  exact mixed (j := 7) hn he (by decide) (by decide) (by decide +kernel) num7

theorem mix08 (hn : threshold ≤ N) (he : Even N) :
    0.00134986854604876861 * BE11.base N - cost N 0 8 ≤ BQ16.cross N 0 8 := by
  rw [show (0.00134986854604876861:ℝ) = ((0.00134986854604876861:ℚ):ℝ) by norm_num]
  exact mixed (j := 8) hn he (by decide) (by decide) (by decide +kernel) num8

theorem mix09 (hn : threshold ≤ N) (he : Even N) :
    0.00137148652025858716 * BE11.base N - cost N 0 9 ≤ BQ16.cross N 0 9 := by
  rw [show (0.00137148652025858716:ℝ) = ((0.00137148652025858716:ℚ):ℝ) by norm_num]
  exact mixed (j := 9) hn he (by decide) (by decide) (by decide +kernel) num9

theorem mix010 (hn : threshold ≤ N) (he : Even N) :
    0.00516686261652234574 * BE11.base N - cost N 0 10 ≤ BQ16.cross N 0 10 := by
  rw [show (0.00516686261652234574:ℝ) = ((0.00516686261652234574:ℚ):ℝ) by norm_num]
  exact mixed (j := 10) hn he (by decide) (by decide) (by decide +kernel) num10

open private Article169.A90N08.disjoint_tags from A90N08
open private Article169.A85N04.widened from A85N04
open private Article169.Next75A17.fee_bound Article169.Next75A17.crossTag
  Article169.Next75A17.fee Article169.Next75A17.digit from Next75A17
open private Article169.BQ11.product_eq Article169.BQ11.early from Route60.Q11
open private Article169.BQ16.apart from Route60.Q16
local notation "tag" => Article169.Next75A17.digit

/-- On the six inner cells covered by the old tagged fees, keep the original
budget. The other five cells are already covered by A93N06.five. -/
private theorem tagged (N : ℕ) (hj : 0 < j) (hk : j < 3 ∨ 4 ≤ j ∧ j < 8) :
    cost N 0 j ≤ Article169.Next75A17.fee N (tag 0 + tag j) := by
  have hne := Nat.ne_of_lt hj
  have hs : keys N 0 j ⊆ Next75A17.rows N := by
    intro t ht
    rcases hk with h | h
    · obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hp,hq⟩ := mem_product.mp hx
      apply mem_union_left
      refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr
        ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
      intro r hr
      rcases mem_insert.mp hr with he | he
      · rw [he]
        exact Article169.BQ11.early (by decide : 0 < 3) hp
      · rw [mem_singleton.mp he]
        exact Article169.BQ11.early h hq
    refine mem_union_right _ (mem_biUnion.mpr ⟨j,mem_Ico.mpr h,?_⟩)
    rw [Anchor57.bag,Article169.BQ11.product_eq N hj]
    exact ht
  exact Article169.Next75A17.fee_bound hs (Article169.Next75A17.crossTag N hne)

private theorem six (N : ℕ) :
    2 * Article169.Next75A17.fee N 0 + cost N 0 1 + cost N 0 2 + cost N 0 4 +
      cost N 0 5 + cost N 0 6 + cost N 0 7 ≤ 2 * Next75A17.pairErr N := by
  apply le_trans _ (Article169.A90N08.disjoint_tags N)
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (tagged (j:=1) N (by decide) (by decide)))
    (tagged (j:=2) N (by decide) (by decide)))
    (tagged (j:=4) N (by decide) (by decide)))
    (tagged (j:=5) N (by decide) (by decide)))
    (tagged (j:=6) N (by decide) (by decide)))
    (tagged (j:=7) N (by decide) (by decide))

/-- The first ten rectangles are repriced, retaining the diagonal and cell 011. -/
theorem pairs_joint (hn : threshold ≤ N) (he : Even N) :
    (0.13259707095853501097 + 0.00091171513405933245) * BE11.base N +
      4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N ≤ A90N08.pairs N + BQ16.cross N 0 11 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hm := A93N06.mix011 hn he
  have h1 := mix01 hn he
  have h2 := mix02 hn he
  have h3 := mix03 hn he
  have h4 := mix04 hn he
  have h5 := mix05 hn he
  have h6 := mix06 hn he
  have h7 := mix07 hn he
  have h8 := mix08 hn he
  have h9 := mix09 hn he
  have h10 := mix010 hn he
  unfold BE11.base at hb hm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 = BQ16.diag N 0 := by
    unfold A93N09.excess A93N09.benchmark
    ring
  unfold A90N08.pairs
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
  linarith only [hb,hm,h00,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,
    six N,Article169.A85N04.widened N,A93N06.five N]

open Best93 (anchorCredit reserve credit credit_nn)
theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.526472734475404393329 * H N + 6.526472734480808394329 * (H N / log N) +
      4/3 * A78N17.plus00 N + anchorCredit N < scored N + BQ16.cross N 0 11 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp := P13.hpos (above hn)
  unfold scored anchorCredit
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (A93N17.grid hn) hb,
    A93N17.first hn he,pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_two hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76656250827166597750 * H N + reserve N) + 2 * H N / 10^107 < score N := by
  unfold score reserve Best92.reserve
  have h := anchor hn he
  unfold scored at h
  have hc := A93N12.core_credit hn he
  unfold A92N05.coeff at hc
  linarith only [h,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    Union92.combined hn,A93N15.short_bound hn he,B90N08.cross_lower hn he,
    A93N20.wing_signed hn he,hc,A93N20.tail_bound hn he,Quartic93.fourth hn he,P13.hpos (above hn)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76656250827166597750 * H N + reserve N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76656250827166597750 * H N + credit N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold credit
  linarith only [h,clean hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76656250827166597750 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,credit_nn hn he]

#print axioms geometry
#print axioms rectangle
#print axioms mixed
#print axioms six
#print axioms pairs_joint
#print axioms anchor
#print axioms lower
#print axioms signed
#print axioms chen


open A90N09.Coupled (pairWave)
open Close86 (gap)
open Overlap93 (rest recovered)
open B90N09 (box)

/-- R93's signed credit and overlap recovery are both retained at the original b170. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.76656250827166597749999999999999999999 * H N + Best93.credit N +
      (A93N10.hits N).card + (recovered N - A90N09.Joint.mass N * (box N).card) / 2 <
      (D b170 N:ℝ) := by
  linarith only [Overlap93.bound hn he,Article169.A94N16.signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

/-- Same box test with its admissible right side increased by twice the gain. -/
theorem gap_lower (hn : threshold ≤ N) (he : Even N) :
    Overlap93.limit N + 0.00001960457229150106 * H N -
      A90N09.Joint.mass N * (box N).card < 2 * gap N := by
  unfold Overlap93.limit gap
  linarith only [margin hn he]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close93.fourth N + rest N + 0.00007841828916600424 * H N <
      pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Close93.fourth gap
  linarith only [hr,Article169.A94N16.signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,Overlap93.combine hn he,
    P13.hpos (above hn)]

/-- An obstruction at exactly the requested counting threshold. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      (Overlap93.limit N + 0.00001960457229150106 * H N <
        A90N09.Joint.mass N * (box N).card ∧
       Close93.fourth N + rest N + 0.00007841828916600424 * H N < pairWave N 4) := by
  by_cases h : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ)
  · exact .inl h
  have hg : gap N ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  exact .inr ⟨by linarith only [gap_lower hn he,hg],by linarith only [wave hn he,hg]⟩

/-- Auxiliary comparison with Count93 at the same counting coefficient.
This abscissa is still greater than b170. -/
theorem log_cut :
    log ((1-0.47606334072826913588344422)/0.47606334072826913588344422) ≤
      0.0958198836267082469207666 := by
  have h := Real.sum_range_sub_log_div_le
    (x:=1-2*0.47606334072826913588344422) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    ((3439258:ℝ)/10^12 + 6e-19) * H N + Best93.credit N +
      A90N09.refund N 0.47606334072826913588344422 / 2 < (D 0.9086276600495842698 N:ℝ) := by
  have h := Article169.A94N16.signed hn he
  rw [P01.split 0.9086276600495842698,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.9086276600495842698)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,hu,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.9086276600495842698 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,Best93.credit_nn hn he,P13.hpos (above hn),
    A90N09.refund_nn hn 0.47606334072826913588344422]

#print axioms margin
#print axioms gap_lower
#print axioms wave
#print axioms obstruction
#print axioms count
#print axioms explicit_count
end Article169.A94N16
